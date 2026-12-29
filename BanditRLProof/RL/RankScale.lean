import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, pp. 100 and 107. Introduce the positive
regularizer and the logarithmic factor for a supplied positive tolerance.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- One plus the squared product of the rank budgets divided by the squared tolerance. -/
def rankRatio (B C ε : ℝ) : ℝ := B^2*C^2/ε^2 + 1

/-- Logarithm of the scaled horizon, dimension and rank ratio. -/
def rankLog (H d : ℕ) (B C ε : ℝ) : ℝ :=
  Real.log (Real.exp 1 * H * d * rankRatio B C ε)

/-- Positive regularization for positive row budget and tolerance. -/
def rankRidge (B C ε : ℝ) : ℝ := B^2 / rankRatio B C ε

theorem rank_scale :
  ∀ (H d : ℕ) (B C ε : ℝ), 0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < ε →
    let l := rankRidge B C ε
    1 ≤ rankRatio B C ε ∧ 1 ≤ rankLog H d B C ε ∧ 0 < l ∧ l*C^2 ≤ ε^2 := by
  intro H d B C ε hh hd hb _ he l
  have hB : 0 < B := zero_lt_one.trans_le hb
  have hr : 1 ≤ rankRatio B C ε := by
    unfold rankRatio
    exact le_add_of_nonneg_left (by positivity)
  have hr' := zero_lt_one.trans_le hr
  refine ⟨hr,?_,div_pos (by positivity) hr',?_⟩
  · have h : Real.exp 1 ≤ Real.exp 1 * H * d * rankRatio B C ε := by
      apply le_trans _ (le_mul_of_one_le_right (by positivity) hr)
      apply le_trans _ (le_mul_of_one_le_right (by positivity) (Nat.one_le_cast.mpr hd))
      exact le_mul_of_one_le_right (Real.exp_pos _).le (Nat.one_le_cast.mpr hh)
    exact (Real.log_exp 1).symm.le.trans (Real.log_le_log (Real.exp_pos _) h)
  · unfold l rankRidge
    rw [div_mul_eq_mul_div,div_le_iff₀ hr']
    unfold rankRatio
    rw [mul_add,mul_div_cancel₀ _ (by positivity : ε^2 ≠ 0)]
    exact le_add_of_nonneg_right (by positivity)

end BanditRLProof.RL.BellmanRank
