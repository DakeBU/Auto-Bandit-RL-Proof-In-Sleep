import BanditRLProof.OnlineDualLosses
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace Tests.OnlineDualLossesCanary

open BanditRL.OnlineLower

theorem zero_convex : ConvexOn ℝ Set.univ (fun x => (0 : ℝ →L[ℝ] ℝ) x) :=
  dual_convex_loss 0

theorem zero_lipschitz : LipschitzWith 0 (fun x => (0 : ℝ →L[ℝ] ℝ) x) :=
  dual_lipschitz_loss 0 0 (by simp)

theorem feedback_value (g : ℕ → ℝ →L[ℝ] ℝ) :
    dualPlay (lossToDual (fun _ h => ∑ i, h i 7)) g 1 = g 0 7 := by
  rw [loss_to_dual_play]
  simp

end Tests.OnlineDualLossesCanary
