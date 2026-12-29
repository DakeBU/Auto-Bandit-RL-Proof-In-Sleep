import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Prod

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
The prediction uses a random seed and earlier data. The current draw is independent of it.
-/

open MeasureTheory ProbabilityTheory Finset
open scoped ProbabilityTheory

noncomputable section

namespace BanditRL.OnlineToBatch

theorem independent_seed_pair {Ω R B D : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace B] [MeasurableSpace D] {P : Measure Ω} [IsProbabilityMeasure P]
    {U : Ω → R} {Y : Ω → B} {Z : Ω → D}
    (hu : Measurable U) (hy : Measurable Y) (hz : Measurable Z)
    (hseed : IndepFun U (fun ω => (Y ω, Z ω)) P) (hpair : IndepFun Y Z P) :
    IndepFun (fun ω => (U ω, Y ω)) Z P := by
  have huy : IndepFun U Y P := hseed.comp measurable_id measurable_fst
  have hyz := hy.prodMk hz
  have huw := hu.prodMk hy
  have h₁ := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hyz.aemeasurable).mp hseed
  have h₂ := (indepFun_iff_map_prod_eq_prod_map_map hy.aemeasurable hz.aemeasurable).mp hpair
  have h₃ := (indepFun_iff_map_prod_eq_prod_map_map hu.aemeasurable hy.aemeasurable).mp huy
  apply (indepFun_iff_map_prod_eq_prod_map_map huw.aemeasurable hz.aemeasurable).mpr
  rw [h₃]
  apply (MeasurableEquiv.prodAssoc (α := R) (β := B) (γ := D)).map_measurableEquiv_injective
  rw [Measure.map_map MeasurableEquiv.prodAssoc.measurable (huw.prodMk hz),
    Measure.prodAssoc_prod, ← h₂]
  exact h₁

theorem past_prediction_independent {Ω R D E : Type*} [MeasurableSpace Ω] [MeasurableSpace R]
    [MeasurableSpace D] [MeasurableSpace E] {P : Measure Ω} [IsProbabilityMeasure P]
    {T : ℕ} (U : Ω → R) (Z : ℕ → Ω → D) (X : ℕ → Ω → E)
    (hu : Measurable U) (hz : ∀ t < T, Measurable (Z t))
    (hdraw : iIndepFun (fun i : Fin T => Z i.val) P)
    (hseed : IndepFun U (fun ω (i : Fin T) => Z i.val ω) P)
    (hpast : ∀ t < T, ∃ A : R × (Fin t → D) → E, Measurable A ∧
      ∀ ω, X t ω = A (U ω, fun j => Z j.val ω))
    {t : ℕ} (ht : t < T) :
    Measurable (X t) ∧ IndepFun (X t) (Z t) P := by
  let i : Fin T := ⟨t, ht⟩
  let S := Iio i
  let J : Finset (Fin T) := {i}
  let emb : Fin t → ↥S := fun j => ⟨⟨j.val, lt_trans j.isLt ht⟩, mem_Iio.mpr j.isLt⟩
  have hd : Disjoint S J := by simp [S, J]
  have hm : ∀ j : Fin T, Measurable (Z j.val) := fun j => hz j.val j.isLt
  let past : Ω → Fin t → D := fun ω j => Z j.val ω
  have hp : Measurable past := measurable_pi_lambda _ fun j => hz _ (lt_trans j.isLt ht)
  have hc : IndepFun past (Z t) P := by
    have hs := hdraw.indepFun_finset S J hd hm
    have hL : Measurable (fun v : ↥S → D => fun j => v (emb j)) :=
      measurable_pi_lambda _ fun j => measurable_pi_apply (emb j)
    have hR : Measurable (fun v : ↥J → D => v ⟨i, mem_singleton_self _⟩) :=
      measurable_pi_apply _
    exact hs.comp hL hR
  have hjoint : IndepFun U (fun ω => (past ω, Z t ω)) P := by
    have hproj : Measurable (fun v : Fin T → D =>
        ((fun j : Fin t => v (emb j).val), v i)) :=
      (measurable_pi_lambda _ fun j => measurable_pi_apply (emb j).val).prodMk
        (measurable_pi_apply i)
    exact hseed.comp measurable_id hproj
  obtain ⟨A, hA, heq⟩ := hpast t ht
  have hx : X t = A ∘ (fun ω => (U ω, past ω)) := funext heq
  rw [hx]
  exact ⟨hA.comp (hu.prodMk hp), (independent_seed_pair hu hp (hz t ht) hjoint hc).comp
    hA measurable_id⟩

end BanditRL.OnlineToBatch
