import BanditRLProof.OnlineDualPlay
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace Tests.OnlineDualPlayCanary

open BanditRL.OnlineLower

theorem first_play (x : ℝ) (g : ℕ → ℝ →L[ℝ] ℝ) :
    dualPlay (fun _ _ => x) g 0 = x := rfl

theorem reads_last (g : ℕ → ℝ →L[ℝ] ℝ) :
    dualPlay (fun _ h => ∑ i, h i 1) g 2 = g 0 1 + g 1 1 := by
  simp [dualPlay, Fin.sum_univ_two]

theorem opposing_slope (s : ℝ) (t : ℕ) (G : ℕ → ℝ) :
    linearRun (dualScalar (fun _ _ => s) (-ContinuousLinearMap.id ℝ ℝ)) G t = -s := by
  rw [dual_scalar_play]
  rfl

theorem one_unit_loss (G : ℕ → ℝ) (n : ℕ) :
    linearCost (dualScalar (fun _ _ => (2:ℝ)) (ContinuousLinearMap.id ℝ ℝ)) G 1 n =
      comparatorRegret (fun t x => (G t • ContinuousLinearMap.id ℝ ℝ) x)
        (dualPlay (fun _ _ => (2:ℝ)) (fun t => G t • ContinuousLinearMap.id ℝ ℝ)) 1 n :=
  dual_scalar_cost _ _ G 1 n

theorem norm_at_zero (φ : ℝ →L[ℝ] ℝ) (hf : ‖φ‖ = 1) :
    ∀ t < 2, ‖(fun _ : ℕ => (0:ℝ)) t • φ‖ = 0 :=
  dual_scalar_norm φ hf (fun _ => 0) 0 2 (by simp)

end Tests.OnlineDualPlayCanary
