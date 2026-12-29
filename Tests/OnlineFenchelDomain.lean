import BanditRLProof.OnlineFenchelDomain

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelDomainCanary

theorem exp_signs :
    let f : ℝ → EReal := fun x => Real.exp x
    fenchelConjugate f (-1) = ⊤ ∧ fenchelConjugate f 0 = 0 ∧
      fenchelConjugate f 1 = -1 := by
  intro f
  have h := exp_conjugate.1
  unfold f
  rw [h,h,h]
  norm_num

theorem no_zero_max (x : ℝ) :
    let f : ℝ → EReal := fun y => Real.exp y
    (inner ℝ (0:ℝ) x : EReal) - f x < fenchelConjugate f 0 := by
  intro f
  have h0 : fenchelConjugate f 0 = 0 := by
    unfold f
    rw [exp_conjugate.1]
    simp
  rw [h0,inner_zero_left]
  change ((0:ℝ):EReal) - (Real.exp x:EReal) < 0
  rw [← EReal.coe_sub,EReal.coe_neg']
  linarith [Real.exp_pos x]

theorem unique_at_one (x : ℝ) :
    (∀ y : ℝ, y - Real.exp y ≤ x - Real.exp x) ↔ x = 0 := by
  simpa using exp_conjugate.2.1 1 one_pos x

end Tests.OnlineFenchelDomainCanary
