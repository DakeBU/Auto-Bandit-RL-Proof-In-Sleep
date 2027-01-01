import BanditRLProof.RL.RankScale
import Mathlib.Algebra.Order.Floor.Ring

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 100. Use the natural ceiling with constant
eight and check its effect on the upper and lower round budgets.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Iteration count conditional on a fixed positive value of the uniform error. -/
def rankRounds (H d : ℕ) (B C ε : ℝ) : ℕ :=
  ⌈8 * (H:ℝ) * d * rankLog H d B C ε⌉₊

theorem rank_rounds :
  ∀ (H d : ℕ) (B C ε : ℝ), 0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < ε →
    let T := rankRounds H d B C ε
    let L := rankLog H d B C ε
    0 < T ∧ 8 * (H:ℝ) * d * L ≤ T ∧ (T:ℝ) ≤ 9 * (H:ℝ) * d * L := by
  intro H d B C ε hh hd hb hc he T L
  have hL : 1 ≤ L := (rank_scale H d B C ε hh hd hb hc he).2.1
  have h : 1 ≤ (H:ℝ) * d * L := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (Nat.one_le_cast.mpr hh) (Nat.one_le_cast.mpr hd)) hL
  have hp : 0 < 8 * (H:ℝ) * d * L := by linarith
  refine ⟨Nat.ceil_pos.mpr hp,Nat.le_ceil _,?_⟩
  exact (Nat.ceil_lt_add_one hp.le).le.trans (by linarith)

end BanditRLProof.RL.BellmanRank
