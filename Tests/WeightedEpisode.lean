import BanditRLProof.RL.WeightedEpisode

namespace Tests.WeightedEpisodeCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem unit_horizon_case : (1 + (1 : ℝ)⁻¹)^1 ≤ Real.exp 1 :=
  by simpa only [Nat.cast_one] using horizon_power 1 1 (by decide) le_rfl

theorem full_horizon_case : (1 + (20 : ℝ)⁻¹)^20 ≤ Real.exp 1 := by
  simpa using horizon_power 20 20 (by decide) le_rfl

theorem no_remaining_cost (a : ℕ → ℝ) :
    (∑ j ∈ range 0, (1 + (4:ℝ)⁻¹)^j * a j) ≤ Real.exp 1 * ∑ j ∈ range 0, a j :=
  power_cost_sum 4 0 (by decide) (by decide) a (by intro j hj; omega)

theorem two_remaining_costs (a : ℕ → ℝ) (h₀ : 0 ≤ a 0) (h₁ : 0 ≤ a 1) :
    (∑ j ∈ range 2, (1 + (3:ℝ)⁻¹)^j * a j) ≤ Real.exp 1 * ∑ j ∈ range 2, a j := by
  have hp (j : ℕ) (h : j < 2) : 0 ≤ a j := by
    interval_cases j
    · exact h₀
    · exact h₁
  exact power_cost_sum 3 2 (by decide) (by decide) a hp

theorem zero_multiplier {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (s : Fin S) (hs : v 0 s ≤ c 0 (s,π 0 s)) :
    (0:ℝ)^0 * v 0 s ≤ (0:ℝ)^0 * c 0 (s,π 0 s) +
      ∫ z, (0:ℝ)^1 * v 1 z ∂M.P 0 (s,π 0 s) :=
  scaled_step M π v c 0 le_rfl 0 s (by simpa using hs)

theorem later_multiplier {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (s : Fin S)
    (hs : v 2 s ≤ c 2 (s,π 2 s) + (3/2:ℝ) * ∫ z, v 3 z ∂M.P 2 (s,π 2 s)) :
    (3/2:ℝ)^2 * v 2 s ≤ (3/2:ℝ)^2 * c 2 (s,π 2 s) +
      ∫ z, (3/2:ℝ)^3 * v 3 z ∂M.P 2 (s,π 2 s) :=
  scaled_step M π v c (3/2) (by norm_num) 2 s hs

end Tests.WeightedEpisodeCanary
