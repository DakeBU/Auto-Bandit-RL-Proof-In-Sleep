import BanditRLProof.RL.LinearRadius
import BanditRLProof.RL.RankRounds
import BanditRLProof.RL.TargetTolerance
import BanditRLProof.RL.AllocatedError

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
Select the tolerance before the round count, then allocate confidence
across rounds and stages.
-/

open BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem linear_schedule :
  ∀ (H d m : ℕ) (W δ α : ℝ),
    0 < H → 0 < d → 0 ≤ W → 0 < δ → δ < 1 → 0 < α →
    let C := max 1 (2*W)
    let ε := targetTolerance H d 1 C α
    let T := rankRounds H d 1 C ε
    let p := δ / (T * (H:ℝ))
    linearBatch H d W ε p ≤ m →
    0 < ε ∧ 0 < T ∧ 0 < p ∧ p < 1 ∧ 0 < m ∧ qRadius d m W H p ≤ ε ∧
      9 * (ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * rankLog H d 1 C ε)) ≤ α ∧
      (T:ℝ) ≤ 27 * H * d * rankLog H d 1 C (targetScale H d α) := by
  intro H d m W δ α hh hd hw hp hp' ha C ε T p hm
  have hC : 1 ≤ C := le_max_left _ _
  obtain ⟨he,hb⟩ := target_tolerance H d 1 C α hh hd le_rfl hC ha
  obtain ⟨ht,_,hr⟩ := rank_rounds H d 1 C ε hh hd le_rfl hC he
  obtain ⟨hp0,hp1,_⟩ := allocated_radius 1 1 H T m δ hh ht hp hp'
  obtain ⟨hm',hs⟩ := linear_radius H d m W ε p hw he hp0 hp1 hm
  have hx : 0 < targetScale H d α := by unfold targetScale; positivity
  have hl := (tolerance_log H d 1 C (targetScale H d α) hh hd le_rfl hC hx (min_le_left _ _)).2
  refine ⟨he,ht,hp0,hp1,hm',hs,hb,hr.trans ?_⟩
  exact (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ 9*(H:ℝ)*d)).trans_eq (by ring)

end BanditRLProof.RL.BellmanRank
