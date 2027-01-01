import BanditRLProof.RL.LinearSchedule
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
An upper bound with explicit logarithms for the chosen batch size in the
small-error regime.
-/

open BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem linear_batch_cost :
  ∀ (H d : ℕ) (W p α : ℝ),
    0 < H → 0 < d → 0 ≤ W → 0 < p → p < 1 → 0 < α → α ≤ 1 →
    let C := max 1 (2*W)
    let ε := targetTolerance H d 1 C α
    let L := rankLog H d 1 C (targetScale H d α)
    let u := 78732 * (d:ℝ)^2 * (H:ℝ)^5 * L / α^2
    (linearBatch H d W ε p : ℝ) ≤ u * (2 + Real.log ((1 + 4*W)*u) + Real.log (2/p)) := by
  intro H d W p α hh hd hw hp hp' ha ha' C ε L u
  have hh1 : 1 ≤ (H:ℝ) := by exact_mod_cast hh
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  have hhh : 1 ≤ (H:ℝ)^3 := one_le_pow₀ hh1
  have hhh' : 1 ≤ (H:ℝ)^2 := one_le_pow₀ hh1
  have hden : 1 ≤ 81*(d:ℝ)*(H:ℝ)^3 := one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le (by norm_num) hd1) hhh
  have hnum : α^2 ≤ 1 := by nlinarith only [ha,ha']
  have hx : 0 < targetScale H d α := by unfold targetScale; positivity
  have hx1 : targetScale H d α ≤ 1 := min_le_left _ _
  have hxeq : targetScale H d α = α^2 / (81 * d * (H:ℝ)^3) :=
    min_eq_right ((div_le_one (by positivity)).mpr (hnum.trans hden))
  have hC : 1 ≤ C := le_max_left _ _
  have hL : 1 ≤ L := (rank_scale H d 1 C (targetScale H d α) hh hd le_rfl hC hx).2.1
  have hL' := zero_lt_one.trans_le hL
  have he : 0 < ε := (target_tolerance H d 1 C α hh hd le_rfl hC ha).1
  have heq : ε^2 = targetScale H d α / (3*L) := Real.sq_sqrt (by positivity)
  have he1 : ε^2 ≤ 1 := by
    rw [heq]
    exact div_le_self hx.le (by linarith only [hL]) |>.trans hx1
  have he' : ε ≤ 1 := by nlinarith only [he1]
  have hu : 2*(9*(H:ℝ))^2*(2*d)/ε^2 = u := by
    unfold u
    rw [heq,hxeq]
    field_simp
    ring
  have ht : 1 ≤ (H:ℝ)^2*d := one_le_mul_of_one_le_of_one_le hhh' hd1
  have h4 : 4/ε ≤ u := by
    rw [← hu,div_le_div_iff₀ he (by positivity)]
    have ha4 : 4*ε ≤ 2*(9*(H:ℝ))^2*(2*d) := by linarith only [ht,he']
    linarith only [mul_le_mul_of_nonneg_right ha4 he.le]
  have hu1 : 1 ≤ u := (one_le_div he |>.mpr (show ε ≤ 4 by linarith only [he'])).trans h4
  have hu' := zero_lt_one.trans_le hu1
  have hb := Real.log_nonneg (one_le_mul_of_one_le_of_one_le
    (show 1 ≤ 1+4*W by linarith only [hw]) hu1)
  have hr := Real.log_nonneg ((one_le_div hp).mpr (show p ≤ 2 by linarith only [hp']))
  have hR : 2*(9*(H:ℝ))^2*Real.log (2/p)/ε^2 ≤ u * Real.log (2/p) := by
    rw [← hu,div_mul_eq_mul_div]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) (by linarith only [hd1])) hr
  simp only [linearBatch,logBatch,hu,max_eq_right hu1,Nat.cast_max]
  apply max_le
  · have ht' := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 4/ε)).le
    linarith only [ht',h4,hu1,mul_nonneg hu'.le hb,mul_nonneg hu'.le hr]
  · apply le_trans (Nat.ceil_lt_add_one (by positivity)).le
    linarith only [hu1,hR]

end BanditRLProof.RL.BellmanRank
