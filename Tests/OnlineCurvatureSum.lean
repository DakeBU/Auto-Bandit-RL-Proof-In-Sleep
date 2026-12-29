import BanditRLProof.OnlineCurvatureSum
import Tests.OnlineNormCurvature
import Tests.OnlineHessianLower
import Tests.OnlineHessianCurvature
import Mathlib.Tactic

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace Tests.OnlineCurvatureSumCanary

open BanditRL.OnlineConvex Tests.OnlineNormCurvatureCanary Tests.OnlineHessianLowerCanary Tests.OnlineHessianCurvatureCanary

theorem doubled :
    normCurvature (fun x : ℝ => ‖x‖) (fun x => sqExt x + sqExt x) univ 4 := by
  convert theorem_4_6 univ_nonempty sq_global sq_global using 1
  norm_num

theorem singleton_any (μ : ℝ) (hm : 0 ≤ μ) :
    normCurvature (fun x : ℝ => ‖x‖) (fun _ => (0 : EReal)) {0} μ := by
  have hd : ({0} : Set ℝ) ⊆ effectiveDomain (fun _ => (0 : EReal)) := fun _ _ => by
    change (0 : EReal) < ⊤
    simp
  apply (curvature_real_iff norm_ok proper_flat hm hd (convex_singleton _)).mpr
  simp

theorem three_squares :
    normCurvature (fun x : ℝ => ‖x‖) (fun x => ∑ _i ∈ Finset.range 3, sqExt x) univ 6 := by
  have h := finite_sum_curvature norm_ok univ_nonempty convex_univ
    (Finset.range 3) (fun _ => sqExt) (fun _ => 2) (fun _ _ => sq_global)
  norm_num [Finset.sum_const] at h ⊢
  exact h

theorem empty_family :
    normCurvature (fun x : ℝ => ‖x‖) (fun _ => (0 : EReal)) univ 0 := by
  simpa using finite_sum_curvature norm_ok univ_nonempty convex_univ
    (∅ : Finset ℕ) (fun _ => sqExt) (fun _ => -1) (by simp)

end Tests.OnlineCurvatureSumCanary
