import BanditRLProof.RL.RankScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Data.Real.Sqrt

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. Logarithm comparison for a derived
explicit accuracy choice in the finite-class policy bound.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem tolerance_log :
  ∀ (H d : ℕ) (B C x : ℝ), 0 < H → 0 < d → 1 ≤ B → 1 ≤ C → 0 < x → x ≤ 1 →
    let L := rankLog H d B C x
    let ε := Real.sqrt (x / (3*L))
    0 < ε ∧ rankLog H d B C ε ≤ 3*L := by
  intro H d B C x hh hd hb hc hx hx' L ε
  have hl : 1 ≤ L := (rank_scale H d B C x hh hd hb hc hx).2.1
  have hl' := zero_lt_one.trans_le hl
  have he : 0 < ε := Real.sqrt_pos.mpr (by positivity)
  refine ⟨he,?_⟩
  have he2 : ε^2 = x / (3*L) := Real.sq_sqrt (by positivity)
  have hr : rankRatio B C ε ≤ rankRatio B C x * (3*L) := by
    unfold rankRatio
    rw [he2,div_div_eq_mul_div,add_mul,one_mul]
    have hp : x^2 ≤ x := by nlinarith
    apply add_le_add _ (by linarith : 1 ≤ 3*L)
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hp
  have harg : 0 < Real.exp 1 * H * d * rankRatio B C ε := by
    unfold rankRatio
    positivity
  have harg' : 0 < Real.exp 1 * H * d * rankRatio B C x := by
    unfold rankRatio
    positivity
  have hj := Real.log_le_log harg (mul_le_mul_of_nonneg_left hr (by positivity))
  rw [← mul_assoc,Real.log_mul harg'.ne' (by positivity),
    Real.log_mul (by norm_num : (3:ℝ) ≠ 0) hl'.ne'] at hj
  change rankLog H d B C ε ≤ L + (Real.log 3 + Real.log L) at hj
  linarith only [hj,hl,Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3),
    Real.log_le_sub_one_of_pos hl']

end BanditRLProof.RL.BellmanRank
