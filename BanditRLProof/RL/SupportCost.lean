import BanditRLProof.RL.SubsetCount

/-!
Agarwal et al., June 27, 2026. Corollary 8.13, p. 104. Bound the logarithm of the number of
candidates for any nonempty family of distinct equal-size supports.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem support_cost :
  ∀ (D s : ℕ) (Φ : Finset (Finset (Fin D))),
    0 < s → s ≤ D → Φ.Nonempty → (∀ i ∈ Φ, i.card = s) →
      Real.log (Fintype.card ↥Φ : ℝ) ≤ s * Real.log (Real.exp 1 * D / s) := by
  intro D s Φ hs hd hn hc
  have hsub : Φ ⊆ UniformLoss.choices D s := by
    intro i hi
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ i,hc i hi⟩
  rw [Fintype.card_coe]
  have hpos : 0 < (Φ.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hn
  exact (Real.log_le_log hpos (Nat.cast_le.mpr (Finset.card_le_card hsub))).trans
    (UniformLoss.count_subsets D s hs hd).2.2

end BanditRLProof.RL.BellmanRank
