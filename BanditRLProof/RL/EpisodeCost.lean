import BanditRLProof.RL.LinearBatchCost
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
Count full episodes for the explicit sufficient linear schedule and bound
all its logarithms.
-/

open BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem episode_cost :
  ∀ (H d : ℕ) (W δ α : ℝ),
    0 < H → 0 < d → 0 ≤ W → 0 < δ → δ < 1 → 0 < α → α ≤ 1 →
    let C := max 1 (2*W)
    let ε := targetTolerance H d 1 C α
    let T := rankRounds H d 1 C ε
    let p := δ / (T * (H:ℝ))
    let m := linearBatch H d W ε p
    let L := rankLog H d 1 C (targetScale H d α)
    let u := 78732 * (d:ℝ)^2 * (H:ℝ)^5 * L / α^2
    let N := 27 * (H:ℝ) * d * L
    Fintype.card (Fin T × Fin m) = T*m ∧
    ((T*m:ℕ):ℝ) ≤ N * (u * (2 + Real.log ((1+4*W)*u) + Real.log (2*N*H/δ))) := by
  intro H d W δ α hh hd hw hδ hδ' ha ha' C ε T p m L u N
  obtain ⟨_,ht,hp,hp',_,_,_,hn⟩ := linear_schedule H d m W δ α hh hd hw hδ hδ' ha le_rfl
  have hx : 0 < targetScale H d α := by unfold targetScale; positivity
  have hl : 0 < L := zero_lt_one.trans_le
    (rank_scale H d 1 C (targetScale H d α) hh hd le_rfl (le_max_left _ _) hx).2.1
  have hu : 0 < u := by unfold u; positivity
  have ht' : 0 < (T:ℝ) := by exact_mod_cast ht
  have hh' : 0 < (H:ℝ) := by exact_mod_cast hh
  have hn' : 0 < N := ht'.trans_le hn
  have hlog : Real.log (2/p) ≤ Real.log (2*N*H/δ) := by
    apply Real.log_le_log (by positivity)
    unfold p
    rw [div_div_eq_mul_div,mul_assoc]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hn hh'.le) (by norm_num)) hδ.le
  refine ⟨by simp,?_⟩
  rw [Nat.cast_mul]
  apply (mul_le_mul_of_nonneg_right hn (Nat.cast_nonneg m)).trans
  apply mul_le_mul_of_nonneg_left _ hn'.le
  apply (linear_batch_cost H d W p α hh hd hw hp hp' ha ha').trans
  exact mul_le_mul_of_nonneg_left (add_le_add_right hlog _) hu.le

end BanditRLProof.RL.BellmanRank
