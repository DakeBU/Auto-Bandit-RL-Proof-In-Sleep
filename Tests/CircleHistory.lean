import BanditRLProof.RL.CircleHistory
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleHistoryCanary

open BanditRLProof.RL.AngularLower

theorem initial_probability (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    angularMass A θ [] = 1 := by rw [angularMass]

theorem length_zero_distribution (A : List Bool → Fin 3 → ℝ) (θ : Fin 3 → ℝ) :
    BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool 0))
      (fun h => angularMass A θ h.toList) :=
  angular_distribution (by decide) A θ 0

theorem full_at_zero_pairs (A : List Bool → Fin 0 → ℝ) (θ : Fin 0 → ℝ) (n : ℕ) :
    ∑ h : List.Vector Bool n, angularMass A θ h.toList = 1 :=
  angular_mass_one A θ n

theorem positive_rare_path (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    0 < angularMass A θ [false,true,false,false] :=
  angular_mass_pos (by decide) A θ _

theorem one_history_split (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    angularMass A θ [false,true] + angularMass A θ [true,true] = angularMass A θ [true] :=
  angular_mass_split A θ _

theorem strict_order_check :
    angularMass (fun h _ => if h.isEmpty then 0 else Real.pi)
      (fun _ : Fin 1 => 0) [false,true] = 9/16 := by
  norm_num [angularMass, BanditRLProof.FixedRegression.signMass, circleMean]

end Tests.CircleHistoryCanary
