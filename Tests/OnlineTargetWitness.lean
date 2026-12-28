import BanditRLProof.OnlineTargetWitness
import Tests.OnlineBracketPrice
import Mathlib.Tactic

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineTargetWitnessCanary

open BanditRL.OnlineLower Tests.OnlineBracketPriceCanary

theorem first_bracket (U : ℝ) :
    lowerBracket 4 U 1 1 1 = 1-4*Real.exp (1/2) := by
  rw [bracket_cancel 4 (by decide) U 1 1 1 (by norm_num)]
  norm_num [targetBias]
  ring

theorem origin_four :
    ∀ g : ℕ → ℝ, (∀ i < 4, ‖g i‖ ≤ 1) → linearCost (fun _ _ => (0:ℝ)) g 0 4 ≤ 1 := by
  simp [real_regret_sum,linearRun]

theorem even_four (U : ℝ) (hu : 0 ≤ U) :
    ∃ g : ℕ → ℝ, (∀ t < 4, |g t| = 1) ∧ ∃ u : ℝ, |u| = U ∧
      1-4*Real.exp (1/2) ≤ ∑ t ∈ range 4, g t * (linearRun (fun _ _ => (0:ℝ)) g t - u) := by
  rw [← first_bracket U]
  exact bracket_witness _ 4 1 (by norm_num) (by norm_num) (by decide) U 1 1 hu
    (by norm_num) (by norm_num) origin_four

theorem even_zero :
    ∃ g : ℕ → ℝ, (∀ t < 4, |g t| = 1) ∧ ∃ u : ℝ, |u| = 0 ∧
      1-4*Real.exp (1/2) ≤ ∑ t ∈ range 4, g t * (linearRun (fun _ _ => (0:ℝ)) g t - u) :=
  even_four 0 le_rfl

theorem upper_closed :
    ∃ g : ℕ → ℝ, (∀ t < 16, |g t| = 2) ∧ ∃ u : ℝ, |u| = 3 ∧
      lowerBracket 16 3 2 1 2 ≤ ∑ t ∈ range 16, g t * (linearRun (fun _ _ => (0:ℝ)) g t - u) :=
  eq_5_2 _ 16 2 (by norm_num) (by norm_num) (by decide) 3 2 1
    (by norm_num) (by norm_num) (by norm_num) (by simp [real_regret_sum,linearRun])

end Tests.OnlineTargetWitnessCanary
