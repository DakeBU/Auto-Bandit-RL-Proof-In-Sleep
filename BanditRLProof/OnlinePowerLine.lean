import BanditRLProof.OnlineWeightedPower
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
/-!
Orabona v10, Corollary 7.22 on printed page 116.
Auxiliary directional identities for real exponents at least two, including coordinates at zero.
-/

open Finset
open Set
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Directional first derivative of the power sum divided by the exponent. -/
def powerSlope {I : Type*} [Fintype I] (p : ℝ) (x h : I → ℝ) : ℝ :=
  ∑ i, |x i| ^ (p-2) * x i * h i

/-- Weighted sum of squared increments in the derivative of the slope. -/
def powerCharge {I : Type*} [Fintype I] (p : ℝ) (x h : I → ℝ) : ℝ :=
  ∑ i, |x i| ^ (p-2) * (h i)^2

theorem absolute_square_power (p x : ℝ) : |x| ^ p = (x^2) ^ (p/2) := by
  rw [← sq_abs x,← Real.rpow_natCast_mul (abs_nonneg _)]
  push_cast
  rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]

theorem absolute_power_derivative {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun z : ℝ => |z| ^ p) (p * (|x| ^ (p-2) * x)) x := by
  simp_rw [absolute_square_power]
  have h := (hasDerivAt_pow 2 x).rpow_const (p := p/2) (Or.inr (by linarith))
  convert h using 1
  rw [show (p-2)/2 = p/2-1 by ring]
  norm_num
  ring

theorem origin_weight {r : ℝ} (hr : 0 ≤ r) :
    HasDerivAt (fun z : ℝ => |z| ^ r * z) ((r+1) * |(0:ℝ)| ^ r) 0 := by
  rw [hasDerivAt_iff_tendsto_slope_zero]
  have hc : Continuous (fun z : ℝ => |z| ^ r) := (Real.continuous_rpow_const hr).comp continuous_abs
  have he : (r+1) * |(0:ℝ)| ^ r = |(0:ℝ)| ^ r := by
    rcases hr.eq_or_lt with h|h
    · simp [← h]
    · simp [Real.zero_rpow h.ne']
  rw [he]
  apply (hc.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr'
  filter_upwards [self_mem_nhdsWithin] with t ht
  have ht' : t ≠ 0 := ht
  simp only [zero_add,mul_zero,sub_zero,smul_eq_mul]
  field_simp

theorem weight_derivative {p : ℝ} (hp : 2 ≤ p) (x : ℝ) :
    HasDerivAt (fun z : ℝ => |z| ^ (p-2) * z) ((p-1) * |x| ^ (p-2)) x := by
  by_cases hx : x = 0
  · subst x
    rw [show p-1 = p-2+1 by ring]
    exact origin_weight (by linarith)
  simp_rw [absolute_square_power]
  have h := ((hasDerivAt_pow 2 x).rpow_const (p := (p-2)/2)
    (Or.inl (pow_ne_zero _ hx))).mul (hasDerivAt_id' x)
  convert h using 1
  rw [Real.rpow_sub_one (pow_ne_zero 2 hx)]
  norm_num
  field_simp
  ring

theorem line_power :
  ∀ {I : Type*} [Fintype I] {p : ℝ}, 2 ≤ p → ∀ (x h : I → ℝ) (t : ℝ),
    HasDerivAt (fun s : ℝ => powerEnergy p (x + s • h))
      (p * powerSlope p (x + t • h) h) t ∧
    HasDerivAt (fun s : ℝ => powerSlope p (x + s • h) h)
      ((p-1) * powerCharge p (x + t • h) h) t := by
  intro I _ p hp x h t
  let v (i : I) := fun s : ℝ => x i + s * h i
  have hd (i : I) : HasDerivAt (v i) (h i) t := by
    simpa only [one_mul] using ((hasDerivAt_id' t).mul_const (h i)).const_add (x i)
  constructor
  · unfold powerEnergy powerSlope
    rw [mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [Function.comp_def,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc]
      using (absolute_power_derivative hp (v i t)).comp t (hd i)
  · unfold powerSlope powerCharge
    rw [mul_sum]
    apply HasDerivAt.fun_sum
    intro i _
    simpa only [Function.comp_def,v,Pi.add_apply,Pi.smul_apply,smul_eq_mul,mul_assoc,sq]
      using ((weight_derivative hp (v i t)).comp t (hd i)).mul_const (h i)

end BanditRL.OnlineLearning.GroupNorm
