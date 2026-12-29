import BanditRLProof.RL.TargetTolerance
import BanditRLProof.RL.SufficientBatch
import BanditRLProof.RL.RankRounds

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. Explicit sufficient statistical and
policy tolerances at the count used by the algorithm.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem finite_schedule :
  ∀ (H d n m : ℕ) (B C K δ α : ℝ),
    0 < H → 0 < d → 0 < n → 1 ≤ B → 1 ≤ C → 0 ≤ K → 0 < δ → δ < 1 → 0 < α →
    let ε := targetTolerance H d B C α
    let T := rankRounds H d B C ε
    sufficientBatch K n H T δ ε ≤ m →
      0 < ε ∧ 0 < T ∧ 0 < m ∧ finiteRadius K n m (δ / (T * (H:ℝ))) ≤ ε ∧
      9 * (ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * rankLog H d B C ε)) ≤ α := by
  intro H d n m B C K δ α hh hd hn hb hc hk hp hp' ha ε T hm
  obtain ⟨he,hbnd⟩ := target_tolerance H d B C α hh hd hb hc ha
  have ht := (rank_rounds H d B C ε hh hd hb hc he).1
  obtain ⟨hm',hr⟩ := sufficient_batch K n H T m δ ε hk hn hh ht hp hp' he hm
  exact ⟨he,ht,hm',hr,hbnd⟩

end BanditRLProof.RL.BellmanRank
