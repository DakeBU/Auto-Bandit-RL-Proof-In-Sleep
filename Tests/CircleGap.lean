import BanditRLProof.RL.CircleGap
import Mathlib.Tactic

open Finset
noncomputable section
namespace Tests.CircleGapCanary

open BanditRLProof.RL.AngularLower

theorem aligned_zero (θ : Fin 1 → ℝ) :
    angularGap (fun _ => θ) θ 0 = 0 := by
  simp [angularGap,circle_aligned (m:=1) (by decide)]

theorem rare_maximum :
    angularGap (fun _ _ => Real.pi) (fun _ : Fin 1 => 0) 0 = 1 := by
  norm_num [angularGap,angularMass,circleMean]

theorem four_time_range (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    angularGap A θ 4 ∈ Set.Icc (0:ℝ) 1 :=
  angular_gap_range (by decide) _ _ _

theorem double_sine (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) (n : ℕ) :
    angularSpread A θ n ≤ 8 * angularGap A θ n := by
  have h := angular_spread_le (m:=2) (by decide) A θ n
  norm_num at h
  exact h

theorem cosine_two (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    (∑ h : List.Vector Bool 2, ∑ j, Real.cos (A h.toList j - θ j) * angularMass A θ h.toList) =
      2 - 4 * angularGap A θ 2 := by
  have h := angular_cosine_sum (m:=2) (by decide) A θ 2
  norm_num at h ⊢
  exact h

theorem empty_gap_continuity (A : List Bool → Fin 0 → ℝ) :
    Continuous (fun θ => angularGap A θ 0) := gap_continuous _ _

theorem spread_check (A : List Bool → Fin 1 → ℝ) :
    Continuous (fun θ => angularSpread A θ 1) := spread_continuous _ _

end Tests.CircleGapCanary
