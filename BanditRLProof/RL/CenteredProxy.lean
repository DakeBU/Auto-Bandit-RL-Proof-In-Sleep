import BanditRLProof.LowerBounds.GaussianHypothesisTesting
import Mathlib.Probability.HasLaw

/-!
Agarwal et al., June 27, 2026. Definition A.2 and its Gaussian example on p. 189. Express the
centered exponential bound with the square of the given scale.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem centered_expression :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (s : ℝ≥0),
    HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P ↔
      Integrable X P ∧
      ∀ t : ℝ, Integrable (fun w => Real.exp (t * (X w - P[X]))) P ∧
        (∫ w, Real.exp (t * (X w - P[X])) ∂P) ≤ Real.exp (t^2 * (s:ℝ)^2 / 2) := by
  intro Ω _ P _ X s
  constructor
  · intro h
    have hi := h.integrable.add (integrable_const (P[X]))
    refine ⟨hi.congr (Filter.Eventually.of_forall fun w => sub_add_cancel _ _),fun t => ⟨h.integrable_exp_mul t,?_⟩⟩
    simpa only [mgf,NNReal.coe_pow,mul_comm ((s:ℝ)^2)] using h.mgf_le t
  · rintro ⟨_,h⟩
    refine ⟨fun t => (h t).1,fun t => ?_⟩
    simpa only [mgf,NNReal.coe_pow,mul_comm ((s:ℝ)^2)] using (h t).2

theorem gaussian_centered :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (s : ℝ≥0), HasLaw X (gaussianReal 0 (s^2)) P →
    P[X] = 0 ∧ HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P := by
  intro Ω _ P _ X s h
  have he : P[X] = 0 := h.integral_eq.trans integral_id_gaussianReal
  refine ⟨he,?_⟩
  simp only [he,sub_zero]
  rw [← HasSubgaussianMGF.id_map_iff h.aemeasurable,h.map_eq]
  exact LowerBounds.hasSubgaussianMGF_id_gaussianReal_zero _

end BanditRLProof.RL.ScalarConcentration
