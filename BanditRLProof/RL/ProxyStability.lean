import BanditRLProof.RL.CenteredProxy
import Mathlib.Tactic.Ring

/-!
Agarwal et al., June 27, 2026. Lemma A.4 on p. 189. Retain centering by the actual expectation
under real scaling and addition of two independent variables.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem scaled_mgf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (Y : Ω → ℝ) (v : ℝ≥0) (h : HasSubgaussianMGF Y v P) (c : ℝ) :
    HasSubgaussianMGF (fun w => c * Y w) (‖c‖₊^2 * v) P := by
  constructor
  · intro t
    simpa only [mul_assoc] using h.integrable_exp_mul (t*c)
  · intro t
    have he : (↑(‖c‖₊^2 * v) : ℝ) * t^2 / 2 = (v:ℝ) * (t*c)^2 / 2 := by
      rw [NNReal.coe_mul,NNReal.coe_pow,coe_nnnorm,Real.norm_eq_abs,sq_abs]
      ring
    rw [he]
    simpa only [mgf,mul_assoc] using h.mgf_le (t*c)

theorem centered_scale :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (s : ℝ≥0), HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P →
    ∀ c : ℝ,
      HasSubgaussianMGF (fun w => c * X w - P[fun a => c * X a]) ((‖c‖₊ * s)^2) P := by
  intro Ω _ P _ X s h c
  rw [mul_pow,integral_const_mul]
  exact (scaled_mgf P _ _ h c).congr (Filter.Eventually.of_forall fun w => mul_sub _ _ _)

theorem centered_pair :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X Y : Ω → ℝ) (s r : ℝ≥0), IndepFun X Y P →
    HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P →
    HasSubgaussianMGF (fun w => Y w - P[Y]) (r^2) P →
    HasSubgaussianMGF (fun w => X w + Y w - P[fun a => X a + Y a])
      ((NNReal.sqrt (s^2 + r^2))^2) P := by
  intro Ω _ P _ X Y s r hi hx hy
  have h1 := ((centered_expression P X s).mp hx).1
  have h2 := ((centered_expression P Y r).mp hy).1
  have hc := hi.comp (φ := fun a : ℝ => a - P[X]) (ψ := fun a : ℝ => a - P[Y])
    (by fun_prop) (by fun_prop)
  rw [NNReal.sq_sqrt,integral_add h1 h2]
  apply (hx.add_of_indepFun hy hc).congr
  exact Filter.Eventually.of_forall fun w => by ring

end BanditRLProof.RL.ScalarConcentration
