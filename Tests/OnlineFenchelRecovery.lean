import BanditRLProof.OnlineFenchelRecovery

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelRecoveryCanary

theorem infinite_constants :
    fenchelConjugate (fenchelConjugate (fun _ : ℝ => ⊥)) = (fun _ => ⊥) ∧
    fenchelConjugate (fenchelConjugate (fun _ : ℝ => ⊤)) = (fun _ => ⊤) := by
  rw [fenchel_of_top,fenchel_of_bottom (fun _ : ℝ => ⊥) 0 rfl,fenchel_of_top]
  simp

theorem mixed_fails_everywhere_else (x : ℝ) (hx : x ≠ 0) :
    fenchelConjugate (fenchelConjugate well) x ≠ well x := by
  rw [failed_recovery.2.2.2.1,fenchel_of_top]
  simp [well,hx]

end Tests.OnlineFenchelRecoveryCanary
