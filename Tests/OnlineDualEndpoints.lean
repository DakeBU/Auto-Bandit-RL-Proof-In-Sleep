import BanditRLProof.OnlineDualEndpoints
import Tests.OnlineDualPlay
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace Tests.OnlineDualEndpointsCanary

open BanditRL.OnlineLower Tests.OnlineDualPlayCanary

theorem max_norm_pair :
    ∃ φ : (ℝ × ℝ) →L[ℝ] ℝ, ‖φ‖ = 1 ∧ φ (3,4) - φ (0,0) = 4 := by
  obtain ⟨φ,h,hp⟩ := dual_separated_points ((3,4) : ℝ × ℝ) (0,0) (by norm_num)
  exact ⟨φ,h,by norm_num [Prod.norm_def,Real.norm_eq_abs,max_def] at hp; exact hp⟩

theorem same_endpoints (n : ℕ) :
    ∃ G : ℕ → ℝ, (∀ t < n, ‖G t‖ = 1) ∧ ∃ y ∈ ({(2:ℝ),2} : Set ℝ),
      0 ≤ linearCost (dualScalar (fun _ _ => (0:ℝ)) 0) G ((0 : ℝ →L[ℝ] ℝ) y) n := by
  simpa using dual_projected_witness (fun _ _ => (0:ℝ)) 0 2 2 (by simp) 1 (by norm_num) n

theorem one_round_endpoint (A : (t : ℕ) → (Fin t → (ℝ →L[ℝ] ℝ)) → ℝ) :
    ∃ g : ℕ → ℝ →L[ℝ] ℝ, (∀ t < 1, ‖g t‖ = 2) ∧ ∃ y ∈ ({(4:ℝ),1} : Set ℝ),
      Real.sqrt 2 * 2 * ‖(4:ℝ)-1‖ * Real.sqrt (1:ℝ) / 4 ≤
        comparatorRegret (fun t x => g t x) (dualPlay A g) y 1 := by
  simpa only [Nat.cast_one] using dual_endpoint_witness A 4 1 (by norm_num) 2 (by norm_num) 1

end Tests.OnlineDualEndpointsCanary
