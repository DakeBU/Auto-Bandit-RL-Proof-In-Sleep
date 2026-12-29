import BanditRLProof.RL.ProxyStability
import BanditRLProof.RL.ProxyTails
import BanditRLProof.ConcentrationSubGaussian
import Mathlib.Tactic.FieldSimp

/-!
Agarwal et al., June 27, 2026. Lemma A.1 on p. 189. Independence, a common mean and common
almost sure bounds suffice for all three inequalities.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem average_proxy {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (n : ℕ) (hn : 1 ≤ n)
    (X : Fin n → Ω → ℝ) (a b m : ℝ)
    (hi : iIndepFun X P) (hm : ∀ i, AEMeasurable (X i) P)
    (hb : ∀ i, ∀ᵐ w ∂P, X i w ∈ Icc a b) (he : ∀ i, P[X i] = m) :
    HasSubgaussianMGF (fun w => (∑ i, X i w)/n - m)
      (Real.toNNReal ((b-a)^2/(4*(n:ℝ)))) P := by
  let Y := fun (i : Fin n) (w : Ω) => X i w - m
  have hs : iIndepFun Y P := hi.comp (fun _ x => x - m) (fun _ => by fun_prop)
  have ha (i : Fin n) : HasSubgaussianMGF (Y i) (Concentration.intervalVarianceProxy a b) P :=
    Concentration.boundedCentered_hasSubgaussianMGF_of_mem_Icc_integral_eq P
      (hm i) (hb i) (he i)
  have hu := HasSubgaussianMGF.sum_of_iIndepFun hs (s := Finset.univ)
    (c := fun _ => Concentration.intervalVarianceProxy a b) (fun i _ => ha i)
  have hh := scaled_mgf P _ _ hu (n:ℝ)⁻¹
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have hc : ‖(n:ℝ)⁻¹‖₊^2 * (∑ _ : Fin n, Concentration.intervalVarianceProxy a b) =
      Real.toNNReal ((b-a)^2/(4*(n:ℝ))) := by
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    apply NNReal.eq
    simp only [Concentration.intervalVarianceProxy,NNReal.coe_mul,NNReal.coe_pow,
      NNReal.coe_natCast,NNReal.coe_div,NNReal.coe_ofNat,coe_nnnorm,Real.norm_eq_abs,
      Real.coe_toNNReal _ (by positivity : 0 ≤ (b-a)^2/(4*(n:ℝ))),div_pow,sq_abs]
    field_simp
    ring
  rw [hc] at hh
  apply hh.congr
  filter_upwards with w
  simp only [Y,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul]
  field_simp

theorem average_tails :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (n : ℕ), 1 ≤ n → ∀ (X : Fin n → Ω → ℝ) (a b m : ℝ), a ≤ b →
    iIndepFun X P → (∀ i, AEMeasurable (X i) P) →
    (∀ i, ∀ᵐ w ∂P, X i w ∈ Icc a b) → (∀ i, P[X i] = m) →
    let Z := fun w => (∑ i, X i w)/n
    ∀ e : ℝ, 0 < e →
    let z := Real.exp (-(2*(n:ℝ)*e^2)/(b-a)^2)
    (a < b → P.real {w | e ≤ Z w - m} ≤ z ∧ P.real {w | e ≤ m - Z w} ≤ z ∧
      P.real {w | e ≤ |Z w - m|} ≤ 2*z) ∧
    (a = b → P.real {w | e ≤ |Z w - m|} = 0) := by
  intro Ω _ P _ n hn X a b m _ hi hm hb he Z e he' z
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  obtain ⟨hp,hz⟩ := proxy_tails P _ _ (average_proxy P n hn X a b m hi hm hb he) e he'
  constructor
  · intro hab
    have hw := sub_pos.mpr hab
    have hpos : 0 < (b-a)^2/(4*(n:ℝ)) := by positivity
    have h := hp (Real.toNNReal_pos.mpr hpos)
    have hu : -(e^2)/(2*((b-a)^2/(4*(n:ℝ)))) = -(2*(n:ℝ)*e^2)/(b-a)^2 := by
      field_simp
      ring
    simpa only [Real.coe_toNNReal _ hpos.le,hu,neg_sub,z,Z] using h
  · intro heq
    exact hz (by simp [heq])

end BanditRLProof.RL.ScalarConcentration
