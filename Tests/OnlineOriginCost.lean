import BanditRLProof.OnlineOriginCost
import Mathlib.Tactic

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Tests.OnlineOriginCostCanary

open BanditRL.OnlineOrigin

theorem first_round (A : LinearPolicy (E := ℝ)) (g : ℕ → ℝ) :
    linearCost A g 0 0 = 0 := by simp [null_cost]

theorem zero_choice (u : ℝ) (t : ℕ) :
    linearCost (fun _ _ => (0:ℝ)) (fun _ => u) 0 t = 0 := by
  simp [null_cost,linearRun]

theorem comparator_one :
    linearCost (fun _ _ => (0:ℝ)) (fun _ => 2) 3 1 = -6 := by
  rw [signed_regret,zero_choice]
  norm_num [show ∀ a b : ℝ, inner ℝ a b = b * a from fun _ _ => rfl]

theorem reversed_sign_fails :
    linearCost (fun _ _ => (0:ℝ)) (fun _ => 2) 3 1 ≠ (6:ℝ) := by
  rw [comparator_one]
  norm_num

theorem strict_first (A : LinearPolicy (E := ℝ)) :
    linearRun A (fun _ => 9) 0 = linearRun A (fun _ => -19) 0 :=
  strict_run A _ _ 0 (by simp)

theorem past_only (A : LinearPolicy (E := ℝ)) (g : ℕ → ℝ) (t : ℕ) :
    linearCost A g 0 t = linearCost A (fun j => if j < t then g j else 200) 0 t := by
  exact strict_cost A _ _ _ (fun i hi => by simp [hi])

theorem arbitrary_carrier {X : Type*} (A : LinearPolicy (E := X)) (g z : ℕ → X)
    (t : ℕ) (hp : ∀ i < t, g i = z i) : linearRun A g t = linearRun A z t :=
  @strict_run X A g z t hp

end Tests.OnlineOriginCostCanary
