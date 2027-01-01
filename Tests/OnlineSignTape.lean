import BanditRLProof.OnlineSignTape
import Mathlib.Tactic

open Finset BanditRL.OnlineBetting BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineSignTapeCanary

open BanditRL.OnlineLower

def midpoint : LinearPolicy (E := ℝ) := fun _ _ => 7/2

def shifted : Domain (E := ℝ) :=
  ⟨Set.Icc 2 5,⟨2,by norm_num⟩,isClosed_Icc,convex_Icc _ _⟩

theorem legal : Feasible shifted midpoint := by
  intro t u
  norm_num [shifted,midpoint]

theorem asymmetric : (2:ℝ) ∈ shifted.carrier ∧ (-2:ℝ) ∉ shifted.carrier := by
  norm_num [shifted]

theorem diameter : Metric.diam shifted.carrier = 3 := by
  change Metric.diam (Set.Icc (2:ℝ) 5) = 3
  rw [Real.diam_Icc (by norm_num)]
  norm_num

theorem norm_first (w : Fin 3 → Bool) : ‖signTape (1:ℝ) 4 w 0‖ = 4 :=
  sign_tape_norm _ _ (by norm_num) (by norm_num) 3 w _ (by decide)

theorem norm_last (w : Fin 3 → Bool) : ‖signTape (1:ℝ) 4 w 2‖ = 4 :=
  sign_tape_norm _ _ (by norm_num) (by norm_num) 3 w _ (by decide)

theorem zero_after (w : Fin 3 → Bool) : signTape (1:ℝ) 4 w 3 = 0 := by
  simp [signTape]

theorem zero_scale (w : Fin 3 → Bool) : signTape (1:ℝ) 0 w 1 = 0 := by
  simp [signTape]

end Tests.OnlineSignTapeCanary
