import Mathlib.Probability.Moments.SubGaussian
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.9, printed p. 27, PDF p. 39.
The chord through the endpoints controls a bounded increment. Its linear contribution vanishes under a weight measurable at the earlier date.
-/

open MeasureTheory ProbabilityTheory
open scoped NNReal

noncomputable section
namespace BanditRL.OnlineDeviation

variable {Ω : Type*} [mΩ : MeasurableSpace Ω]

theorem exp_chord (B x t : ℝ) (hB : 0 < B) (hx : |x| ≤ B) :
    Real.exp (t * x) ≤ Real.cosh (t * B) + Real.sinh (t * B) / B * x := by
  let a := (B + x) / (2 * B)
  let b := (B - x) / (2 * B)
  have ha : 0 ≤ a := div_nonneg (by linarith [(abs_le.mp hx).1]) (by positivity)
  have hb : 0 ≤ b := div_nonneg (sub_nonneg.mpr (abs_le.mp hx).2) (by positivity)
  have hab : a + b = 1 := by unfold a b; field_simp; ring
  have harg : a * (t * B) + b * (-(t * B)) = t * x := by
    unfold a b
    field_simp
    ring
  have h := convexOn_exp.2 (Set.mem_univ (t * B)) (Set.mem_univ (-(t * B))) ha hb hab
  simp only [smul_eq_mul, harg] at h
  refine h.trans_eq ?_
  rw [← Real.cosh_add_sinh, ← Real.cosh_sub_sinh]
  unfold a b
  field_simp
  ring

theorem bounded_multiplier (μ : Measure Ω) (W X : Ω → ℝ)
    (hw : Integrable W μ) (hx : AEStronglyMeasurable X μ)
    (C : ℝ) (hC : ∀ᵐ ω ∂μ, |X ω| ≤ C) :
    Integrable (W * X) μ := by
  exact hw.mul_bdd (c := C) hx (by simpa only [Real.norm_eq_abs] using hC)

theorem centered_weight (μ : Measure Ω) [IsProbabilityMeasure μ]
    (m : MeasurableSpace Ω) (hm : m ≤ mΩ) (W X : Ω → ℝ)
    (hw : Measurable[m] W) (hx : Integrable X μ)
    (hi : Integrable (W * X) μ) (hc : μ[X | m] =ᵐ[μ] (fun _ => 0)) :
    (∫ ω, W ω * X ω ∂μ) = 0 := by
  have he : μ[W * X | m] =ᵐ[μ] (fun _ => 0) := by
    refine (condExp_mul_of_stronglyMeasurable_left hw.stronglyMeasurable hi hx).trans ?_
    filter_upwards [hc] with ω h
    rw [Pi.mul_apply, h, mul_zero]
  change (∫ ω, (W * X) ω ∂μ) = 0
  rw [← integral_condExp hm, integral_congr_ae he]
  simp

end BanditRL.OnlineDeviation
