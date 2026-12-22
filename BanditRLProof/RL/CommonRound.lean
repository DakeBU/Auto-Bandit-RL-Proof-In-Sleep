import Mathlib.Analysis.MeanInequalities
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 106. Select a single round from a bound
on the accumulated cost at each stage.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem common_round :
  ∀ (H T : ℕ) (b : ℝ) (u : ℕ → ℕ → ℝ), 0 < T →
    (∀ h < H, ∑ t ∈ Finset.range T, u t h ≤ b) →
    ∃ t < T, ∑ h ∈ Finset.range H, u t h ≤ H*b/T := by
  intro H T b u ht hb
  have hT : (T : ℝ) ≠ 0 := by positivity
  have h : (∑ t ∈ Finset.range T, ∑ j ∈ Finset.range H, u t j) ≤
      ∑ _t ∈ Finset.range T, (H:ℝ)*b/T := by
    rw [Finset.sum_comm,Finset.sum_const,Finset.card_range,nsmul_eq_mul,
      mul_div_cancel₀ _ hT]
    simpa only [Finset.card_range,nsmul_eq_mul] using Finset.sum_le_card_nsmul
      (Finset.range H) (fun j => ∑ t ∈ Finset.range T, u t j) b
      (fun j hj => hb j (Finset.mem_range.mp hj))
  obtain ⟨t,ht',hs⟩ := Finset.exists_le_of_sum_le (Finset.nonempty_range_iff.mpr ht.ne') h
  exact ⟨t,Finset.mem_range.mp ht',hs⟩

end BanditRLProof.RL.BellmanRank
