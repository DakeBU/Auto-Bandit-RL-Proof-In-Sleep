import BanditRLProof.OnlineHessianCurvature
import Tests.OnlineNormCurvature
import Tests.OnlineHessianLower
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineHessianCurvatureCanary

open BanditRL.OnlineConvex Tests.OnlineNormCurvatureCanary Tests.OnlineHessianLowerCanary

def sqExt (x : ℝ) : EReal := (sqFun x : EReal)

theorem sq_proper : SourceProper sqExt :=
  ⟨fun _ => EReal.coe_ne_bot _,0,sqFun 0,rfl⟩

theorem sq_domain : effectiveDomain sqExt = univ := by
  ext x
  simp [effectiveDomain,sqExt]

theorem sq_convex : IsConvexExtended sqExt := by
  rw [convexExtended_iff_toReal _ sq_proper.1,sq_domain]
  refine ⟨convex_univ,?_⟩
  intro x _ y _ a b ha hb he
  simp only [sqExt,sqFun,EReal.toReal_coe,smul_eq_mul]
  obtain rfl : b = 1-a := by linarith
  nlinarith only [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x-y))]

theorem sq_global : normCurvature (fun x : ℝ => ‖x‖) sqExt univ 2 := by
  rw [← sq_domain]
  apply theorem_4_3_hessian norm_ok sq_proper sq_convex (by norm_num)
  intro x _ y _
  refine ⟨univ,isOpen_univ,subset_univ _,sq_domain.ge,?_,?_⟩
  · simpa only [sqExt,EReal.toReal_coe] using sq_regular
  · intro a _
    simp only [sqExt,EReal.toReal_coe,sq_hessian,scalar_pair,Real.norm_eq_abs,sq_abs]
    exact le_of_eq (by ring)

theorem sq_restricted : normCurvature (fun x : ℝ => ‖x‖) sqExt (Icc 0 1) 2 := by
  refine curvature_of_quadratic_planes norm_ok sq_proper (by norm_num)
    (by rw [sq_domain]; exact subset_univ _) (convex_Icc 0 1) ?_
  intro y _
  refine ⟨gradient sqFun y,fun x _ => ?_⟩
  simpa only [sqExt,EReal.toReal_coe] using sq_bound x y

end Tests.OnlineHessianCurvatureCanary
