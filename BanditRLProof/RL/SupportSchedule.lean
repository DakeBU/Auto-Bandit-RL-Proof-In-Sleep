import BanditRLProof.RL.SupportRadius
import BanditRLProof.RL.TargetTolerance
import BanditRLProof.RL.RankRounds

/-!
Agarwal et al., June 27, 2026. Corollary 8.13, p. 104. Choose a number of rounds and a
sufficient integer batch size from the target accuracy and selection cost.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem support_schedule :
  ∀ (H s n m A : ℕ) (B C K W δ α J : ℝ),
    0 < H → 0 < s → 0 < n → 0 < A → 1 ≤ B → 1 ≤ C →
    0 ≤ K → 0 ≤ W → 0 < δ → δ < 1 → 0 < α → Real.log (n:ℝ) ≤ J →
    let ε := targetTolerance H s B C α
    let T := rankRounds H s B C ε
    supportBatch K W A s ε (J + Real.log (T*(H:ℝ)/δ)) ≤ m →
      0 < ε ∧ 0 < T ∧ 0 < m ∧
      supportRadius K W A s m (δ / (T * (H:ℝ)) / n) ≤ ε ∧
      9 * (ε * Real.sqrt ((s:ℝ) * (H:ℝ)^3 * rankLog H s B C ε)) ≤ α := by
  intro H s n m A B C K W δ α J hh hs hn ha hb hc hk hw hp hp' hα hj ε T hm
  obtain ⟨he,hbnd⟩ := target_tolerance H s B C α hh hs hb hc hα
  have ht := (rank_rounds H s B C ε hh hs hb hc he).1
  let p := δ / (T * (H:ℝ)) / n
  have hp0 : 0 < p := by unfold p; positivity
  have ht' : 1 ≤ T * (H:ℝ) := by exact_mod_cast (show 1 ≤ T*H by exact Nat.mul_pos ht hh)
  have hn' : 1 ≤ (n:ℝ) := by exact_mod_cast hn
  have hp1 : p < 1 := by
    exact (div_le_self (by positivity) hn').trans_lt ((div_le_self hp.le ht').trans_lt hp')
  have hlog : Real.log (1/p) ≤ J + Real.log (T*(H:ℝ)/δ) := by
    rw [show 1/p = n * (T*(H:ℝ)/δ) by unfold p; field_simp,
      Real.log_mul (by positivity) (by positivity)]
    exact add_le_add hj le_rfl
  obtain ⟨hm',hr⟩ := support_radius K W A s m ε p _ hk hw ha hs he hp0 hp1 hlog hm
  exact ⟨he,ht,hm',hr,hbnd⟩

end BanditRLProof.RL.BellmanRank
