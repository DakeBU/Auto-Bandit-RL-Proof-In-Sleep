import BanditRLProof.RL.AngleMoments
import Tests.AnglePathRisk
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleMomentsCanary

open BanditRLProof.RL.AngularLower Tests.AnglePathRiskCanary

theorem one_pair_average (A : List Bool → Fin 1 → ℝ) :
    (∫ θ, angularGap A θ 3 ∂angularPrior 1) ∈ Set.Icc (0:ℝ) 1 :=
  averaged_gap_range (by decide) A _

theorem spread_pair (A : List Bool → Fin 1 → ℝ) :
    (∫ θ, angularSpread A θ 0 ∂angularPrior 1) ≤ 4*(∫ θ, angularGap A θ 0 ∂angularPrior 1) := by
  simpa using averaged_spread_le (by decide) A 0

theorem info_one (A : List Bool → Fin 1 → ℝ) :
    3*(∫ θ, angularInfo A θ 1 ∂angularPrior 1) ≤ 4*(∫ θ, angularGap A θ 0 ∂angularPrior 1) := by
  simpa [averaged_info_start] using averaged_info_step (by decide) A 0

theorem square_zero (A : List Bool → Fin 1 → ℝ) (t : ℕ) :
    0 ≤ (∫ θ, angularInfo A θ t ∂angularPrior 1) := by
  simpa using averaged_young (by decide) A t 0

end Tests.AngleMomentsCanary
