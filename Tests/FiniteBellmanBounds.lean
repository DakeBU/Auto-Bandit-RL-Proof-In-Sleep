import BanditRLProof.RL.FiniteBellmanBounds

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.FiniteBellmanBoundsCanary

theorem separate_events (M : Model Unit Bool) (q : Fin 4 → ℕ → Unit × Bool → ℝ)
    (ρ : Fin 4 → ℕ → Unit → Bool) (hc : ∀ g, consistent 2 (q g) (ρ g))
    (hb : ∀ g h, h < 2 → ∀ x, |q g h x| ≤ 2)
    (ν : Measure ((Unit × Bool) × Unit)) [IsProbabilityMeasure ν] :
    let b := Real.sqrt (2 * Real.log 96 / 9)
    uniformEvent ν (scoreFamily M 2 q 1) 9 (1/12) (6*b) ∧
    uniformEvent ν (weightedFamily M 2 q ρ 1) 9 (1/12) (12*b) := by
  have he := finite_bellman_bounds M 2 3 9 (1/2) q ρ (by decide) (by decide) (by decide)
    (by norm_num) (by norm_num) hc (by simpa using hb) 1 (by decide) ν
  norm_num at he ⊢
  exact he

theorem one_action (M : Model Unit Unit) (q : Bool → ℕ → Unit × Unit → ℝ)
    (ρ : Bool → ℕ → Unit → Unit) :
    scoreFamily M 1 q = weightedFamily M 1 q ρ := by
  funext h g z
  rcases z with ⟨⟨s,a⟩,y⟩
  simp [scoreFamily,weightedFamily,importanceLoss,propensityWeight,matchMass]

end Tests.FiniteBellmanBoundsCanary
