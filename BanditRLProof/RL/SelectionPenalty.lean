import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Bound the comparator and absorb the
additional term incurred by the empirical selection rule.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem selection_penalty :
  ∀ (H d : ℕ) (ε L y : ℝ), 0 < H → 0 < d → 0 < ε → 1 ≤ L →
    y^2 ≤ 40 * ε^2 * (d:ℝ) * (H:ℝ)^3 * L →
    let r := ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * L)
    y ≤ 7*r ∧ y + 2*H*ε ≤ 9*r := by
  intro H d ε L y hh hd he hl hy r
  have hp : 0 < L := zero_lt_one.trans_le hl
  have hr : y ≤ 7*r := by
    apply le_of_sq_le_sq _ (by unfold r; positivity)
    unfold r
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity)]
    exact hy.trans (by nlinarith only [show 0 ≤ ε^2 * (d:ℝ) * (H:ℝ)^3 * L by positivity])
  have hH : (H:ℝ) ≤ Real.sqrt ((d:ℝ) * (H:ℝ)^3 * L) := by
    apply Real.le_sqrt_of_sq_le
    have h : 1 ≤ (d:ℝ)*H*L := one_le_mul_of_one_le_of_one_le
      (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hd) (Nat.one_le_cast.mpr hh)) hl
    exact (le_mul_of_one_le_right (sq_nonneg (H:ℝ)) h).trans (le_of_eq (by ring))
  have hs : ε*H ≤ r := mul_le_mul_of_nonneg_left hH he.le
  exact ⟨hr,by linarith⟩

end BanditRLProof.RL.BellmanRank
