import BanditRLProof.OnlineAntipodes
import Tests.OnlineDualLosses
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace Tests.OnlineAntipodesCanary

open BanditRL.OnlineLower Tests.OnlineDualLossesCanary

theorem product_antipodes :
    ∃ v : ℝ × ℝ, ‖v‖ = 3 ∧ v ≠ -v ∧ ‖v - -v‖ = 2*3 :=
  normed_antipodes _ (by norm_num)

theorem boundary_at_zero (A : (t : ℕ) → (Fin t → (ℝ →L[ℝ] ℝ)) → ℝ) :
    ∃ g : ℕ → ℝ →L[ℝ] ℝ, (∀ t < 0, ‖g t‖ = 2) ∧ ∃ y : ℝ, ‖y‖ = 3 ∧
      0 ≤ comparatorRegret (fun t x => g t x) (dualPlay A g) y 0 := by
  simpa only [Nat.cast_zero,Real.sqrt_zero,mul_zero,zero_div] using
    fixed_size_dual A 3 2 (by norm_num) (by norm_num) 0

end Tests.OnlineAntipodesCanary
