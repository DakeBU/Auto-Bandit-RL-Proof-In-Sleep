import BanditRLProof.RL.FilteredTilts

/-!
Agarwal et al., June 27, 2026. Theorem A.5 on p. 190. Sum the squared scales and derive an
unconditional sub-Gaussian bound for the original sum.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem square_budget (n : ℕ) (s : ℕ → ℝ≥0) (t : ℝ) :
    (∑ i ∈ Finset.range n, t^2 * (s i:ℝ)^2 / 2) =
      ((∑ i ∈ Finset.range n, (s i)^2 : ℝ≥0):ℝ) * t^2 / 2 := by
  rw [← Finset.sum_div,← Finset.mul_sum,NNReal.coe_sum,mul_comm (t^2)]
  simp only [NNReal.coe_pow]

theorem filtered_proxy :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ) (s : ℕ → ℝ≥0),
    (∀ i < n, Measurable[F (i+1)] (X i)) →
    (∀ i < n, ∀ t : ℝ, Integrable (fun w => Real.exp (t * X i w)) P) →
    (∀ i < n, ∀ t : ℝ, P[fun w => Real.exp (t * X i w) | F i] ≤ᵐ[P]
      (fun _ => Real.exp (t^2 * (s i:ℝ)^2 / 2))) →
    HasSubgaussianMGF (fun w => ∑ i ∈ Finset.range n, X i w)
      (∑ i ∈ Finset.range n, (s i)^2) P := by
  intro Ω _ P _ F n X s hx hi hc
  have hm (t : ℝ) := filtered_tilts P F n X t (fun i => t^2 * (s i:ℝ)^2 / 2)
    hx hi (fun i h => hc i h t)
  refine ⟨(hm 0).integrable_exp_mul,fun t => ?_⟩
  rw [← square_budget]
  exact (hm t).mgf_le

end BanditRLProof.RL.ScalarConcentration
