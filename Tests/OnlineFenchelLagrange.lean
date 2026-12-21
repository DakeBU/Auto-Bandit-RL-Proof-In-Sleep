import BanditRLProof.OnlineFenchelLagrange

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelLagrangeCanary

theorem opposite_multipliers :
    (⨅ x : ℝ, (0 : EReal) + (inner ℝ (2:ℝ) (x-3) : EReal) +
      (inner ℝ (-2:ℝ) (x-5) : EReal)) = ((4 : ℝ) : EReal) := by
  let A := ContinuousLinearMap.id ℝ ℝ
  have h := fixed_lagrange_infimum (fun _ : ℝ => (0 : EReal)) (by simp) A A 3 2 5 (-2)
  have ha : -(ContinuousLinearMap.adjoint A) 2 - (ContinuousLinearMap.adjoint A) (-2) = 0 := by
    rw [map_neg,sub_self]
  have pair (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
  refine h.trans ?_
  rw [ha,show fenchelConjugate (fun _ : ℝ => (0:EReal)) 0 = 0 by
    simp [fenchelConjugate],sub_zero,pair,pair]
  norm_num

theorem empty_effective_domain (l v : ℝ) :
    (⨅ x : ℝ, (⊤ : EReal) + (inner ℝ l (x-1) : EReal) + (inner ℝ v (x-3) : EReal)) = ⊤ := by
  let A := ContinuousLinearMap.id ℝ ℝ
  have h := fixed_lagrange_infimum (fun _ : ℝ => (⊤ : EReal)) (by simp) A A 1 l 3 v
  rw [show fenchelConjugate (fun _ : ℝ => (⊤ : EReal))
       (-(ContinuousLinearMap.adjoint A) l - (ContinuousLinearMap.adjoint A) v) = ⊥ by
         simp [fenchelConjugate,EReal.sub_top], EReal.sub_bot (EReal.coe_ne_bot _)] at h
  exact h

end Tests.OnlineFenchelLagrangeCanary
