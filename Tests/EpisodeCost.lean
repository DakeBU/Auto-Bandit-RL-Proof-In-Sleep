import BanditRLProof.RL.EpisodeCost

open BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.EpisodeCostCanary

theorem transition_indices (H T m : ℕ) :
    Fintype.card ((Fin T × Fin m) × Fin H) = T*m*H := by
  simp

theorem transition_bound (H d : ℕ) (W δ α : ℝ) :
    0 < H → 0 < d → 0 ≤ W → 0 < δ → δ < 1 → 0 < α → α ≤ 1 →
    let C := max 1 (2*W)
    let ε := targetTolerance H d 1 C α
    let T := rankRounds H d 1 C ε
    let p := δ / (T * (H:ℝ))
    let m := linearBatch H d W ε p
    let L := rankLog H d 1 C (targetScale H d α)
    let u := 78732 * (d:ℝ)^2 * (H:ℝ)^5 * L / α^2
    let N := 27 * (H:ℝ) * d * L
    (Fintype.card ((Fin T × Fin m) × Fin H) : ℝ) ≤
      N * (u * (2 + Real.log ((1+4*W)*u) + Real.log (2*N*H/δ))) * H := by
  intro hh hd hw hδ hδ' ha ha' C ε T p m L u N
  rw [transition_indices,Nat.cast_mul]
  exact mul_le_mul_of_nonneg_right (episode_cost H d W δ α hh hd hw hδ hδ' ha ha').2
    (Nat.cast_nonneg _)

end Tests.EpisodeCostCanary
