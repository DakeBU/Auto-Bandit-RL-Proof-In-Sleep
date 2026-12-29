import BanditRLProof.OnlineHessianLower
import Tests.OnlineNormCurvature
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineHessianLowerCanary

open BanditRL.OnlineConvex Tests.OnlineNormCurvatureCanary

def sqFun (x : ℝ) := x^2

theorem sq_regular : ContDiffOn ℝ 2 sqFun univ :=
  (contDiff_id.pow 2).contDiffOn

theorem sq_gradient : gradient sqFun = (fun x : ℝ => 2*x) := by
  funext x
  have h : HasDerivAt sqFun (2*x) x := by
    simpa [sqFun] using hasDerivAt_pow 2 x
  exact h.hasGradientAt'.gradient

theorem sq_hessian (z d : ℝ) : fderiv ℝ (gradient sqFun) z d = 2*d := by
  rw [sq_gradient,((hasDerivAt_id' z).const_mul 2).hasFDerivAt.fderiv]
  simp [mul_comm]

theorem scalar_pair (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y

theorem sq_bound (x y : ℝ) :
    sqFun y + inner ℝ (gradient sqFun y) (x-y) + 2/2 * ‖x-y‖^2 ≤ sqFun x := by
  apply hessian_lower (p := fun x => ‖x‖) isOpen_univ (subset_univ _) sq_regular
  intro a _
  rw [sq_hessian,Real.norm_eq_abs,sq_abs,scalar_pair]
  exact le_of_eq (by ring)

theorem eq_bound (x y : ℝ) :
    sqFun y + inner ℝ (gradient sqFun y) (x-y) + 2/2 * ‖x-y‖^2 = sqFun x := by
  rw [sq_gradient,Real.norm_eq_abs,sq_abs,scalar_pair]
  unfold sqFun
  ring

end Tests.OnlineHessianLowerCanary
