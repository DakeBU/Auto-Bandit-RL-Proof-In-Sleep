import BanditRLProof.OnlineLearningRegret
import BanditRLProof.OnlineIndependentQuery
import Mathlib.Probability.Martingale.Basic
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.10, printed pp. 27–29, PDF pp. 39–41.
The next observation is independent of the strict prefix. Testing the loss against each past event identifies its conditional mean.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineRisk

variable {Ω D V : Type*} [mΩ : MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]

def observationPast (Z : ℕ → Ω → D) (t : ℕ) (ω : Ω) : Fin t → D := fun j => Z j.val ω

def population (ρ : Measure D) (f : V → D → ℝ) (v : V) : ℝ := ∫ z, f v z ∂ρ

theorem conditional_query (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ)
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0 : ℝ) 1)
    (U : Ω → V) (Y : Ω → D) (hu : Measurable[m] U) (hy : Measurable[mΩ] Y)
    (hl : @Measure.map Ω D mΩ _ Y P = ρ) (hi : Indep m (MeasurableSpace.comap Y inferInstance) P) :
    P[fun ω => f (U ω) (Y ω) | m] =ᵐ[P] fun ω => population ρ f (U ω) := by
  letI : MeasurableSpace Ω := mΩ
  have hU : Measurable[mΩ] U := hu.mono hm le_rfl
  have hL : Measurable (fun ω => f (U ω) (Y ω)) := hf.comp (hU.prodMk hy)
  have hI : Integrable (fun ω => f (U ω) (Y ω)) P := by
    apply Integrable.of_bound hL.aestronglyMeasurable 1
    exact Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs, abs_of_nonneg (hb _ _).1]
      exact (hb _ _).2
  have hpop : StronglyMeasurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right
  have hN : Integrable (fun ω => population ρ f (U ω)) P :=
    (OnlineToBatch.independent_query f hf U Y hU hy hl
      (indep_of_indep_of_le_left hi hu.comap_le) hI).1
  symm
  refine ae_eq_condExp_of_forall_setIntegral_eq hm hI (fun s _ _ => hN.integrableOn) ?_
    (hpop.comp_measurable hu).aestronglyMeasurable
  intro s hs _
  have hs' : MeasurableSet[mΩ] s := hm s hs
  let J := s.indicator (fun _ => (1 : ℝ))
  let W := fun ω => (U ω, J ω)
  let g := fun (p : V × ℝ) (z : D) => p.2 * f p.1 z
  have hw : Measurable[m] W := hu.prodMk (measurable_const.indicator hs)
  have hg : Measurable (Function.uncurry g) :=
    measurable_fst.snd.mul (hf.comp (measurable_fst.fst.prodMk measurable_snd))
  have right : (fun ω => g (W ω) (Y ω)) = s.indicator (fun ω => f (U ω) (Y ω)) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [W, J, g, h]
  have left : (fun ω => ∫ z, g (W ω) z ∂ρ) =
      s.indicator (fun ω => population ρ f (U ω)) := by
    funext ω
    by_cases h : ω ∈ s <;> simp [W, J, g, h, population]
  have gi : Integrable (fun ω => g (W ω) (Y ω)) P := by
    rw [right]
    exact hI.indicator hs'
  have eq := (OnlineToBatch.independent_query g hg W Y (hw.mono hm le_rfl) hy hl
    (indep_of_indep_of_le_left hi hw.comap_le) gi).2
  rw [← integral_indicator hs', ← integral_indicator hs', ← left, ← right]
  exact eq

theorem observation_filtration (P : Measure Ω) [IsProbabilityMeasure P]
    {T : ℕ} (Z : ℕ → Ω → D) (hz : ∀ t < T, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin T => Z i.val) P) :
    ∃ F : Filtration (Fin (T+1)) mΩ,
      (∀ i, F i = MeasurableSpace.comap (observationPast Z i.val) inferInstance) ∧
      ∀ i : Fin T, Measurable[F i.succ] (Z i.val) ∧
        Indep (F i.castSucc) (MeasurableSpace.comap (Z i.val) inferInstance) P := by
  let A := fun i : Fin (T+1) => MeasurableSpace.comap (observationPast Z i.val) inferInstance
  have read (i : Fin (T+1)) : Measurable[A i] (observationPast Z i.val) :=
    Measurable.of_comap_le le_rfl
  have inc : Monotone A := by
    intro i j hij
    apply measurable_iff_comap_le.mp
    refine @measurable_pi_lambda Ω (Fin i.val) (fun _ => D) (A j) _ _ fun k => ?_
    exact (measurable_pi_apply (Fin.castLE hij k)).comp (read j)
  have bounded (i : Fin (T+1)) : A i ≤ mΩ := by
    apply measurable_iff_comap_le.mp
    refine measurable_pi_lambda _ fun k => hz k.val ?_
    omega
  refine ⟨⟨A, inc, bounded⟩, fun _ => rfl, fun i => ⟨?_, ?_⟩⟩
  · exact (measurable_pi_apply (Fin.last i.val)).comp (read i.succ)
  · have h := hi.indepFun_finset (Iio i) {i} (by simp) (fun j => hz j.val j.isLt)
    let past : (↥(Iio i) → D) → (Fin i.val → D) :=
      fun v j => v ⟨⟨j.val, j.isLt.trans i.isLt⟩, mem_Iio.mpr j.isLt⟩
    let now : (↥({i} : Finset (Fin T)) → D) → D := fun v => v ⟨i, by simp⟩
    have hp : Measurable past := measurable_pi_lambda _ fun j =>
      measurable_pi_apply (⟨⟨j.val, j.isLt.trans i.isLt⟩, mem_Iio.mpr j.isLt⟩ : ↥(Iio i))
    have hn : Measurable now := measurable_pi_apply (⟨i, by simp⟩ : ↥({i} : Finset (Fin T)))
    exact h.comp hp hn

end BanditRL.OnlineRisk
