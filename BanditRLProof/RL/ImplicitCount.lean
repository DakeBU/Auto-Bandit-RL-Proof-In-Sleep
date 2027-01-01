import BanditRLProof.RL.RateJump
import BanditRLProof.RL.RankRounds

/-!
Agarwal et al., June 27, 2026. Separate parameter analysis for Theorem 8.6, p. 100. The two
sides of the implicit round equation can cross without a positive integer solution.
-/

open Filter
open scoped Topology

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem jump_branches (c : ℝ) (t : ℕ) (ht : 0 < t) :
    let N := ⌈2*c⌉₊
    jumpRate c 1 ((1/2)/t) = if t ≤ N then (Real.exp (N/c))⁻¹ else 1 := by
  intro N
  have ht' : 0 < (t:ℝ) := by positivity
  have h : (1:ℝ)/2 ≤ (1/2)/t*N ↔ t ≤ N := by
    rw [div_mul_eq_mul_div,le_div_iff₀ ht',mul_le_mul_iff_right₀ (by norm_num : (0:ℝ) < 1/2)]
    exact Nat.cast_le
  simp only [jumpRate,show ⌈2*c⌉₊ = N by rfl,h,max_self,Nat.cast_one,div_one]

theorem implicit_count :
  ∀ c : ℝ, 0 < c →
    ¬ ∃ T : ℕ, 0 < T ∧
      T = ⌈c * rankLog 1 1 1 1 (jumpRate c 1 ((1/2)/T))⌉₊ := by
  rintro c hc ⟨t,ht,he⟩
  let N := ⌈2*c⌉₊
  have hn : 2*c ≤ N := Nat.le_ceil _
  have hl (b : ℝ) : rankLog 1 1 1 1 b = 1 + Real.log (1/b^2 + 1) := by
    simp only [rankLog,rankRatio,Nat.cast_one,one_pow,mul_one]
    rw [Real.log_mul (Real.exp_pos _).ne' (by positivity),Real.log_exp]
  rw [jump_branches c t ht,hl] at he
  by_cases h : t ≤ N
  · rw [if_pos h] at he
    have hx : Real.log ((Real.exp (N/c))^2) <
        Real.log (1 / (Real.exp (N/c))⁻¹^2 + 1) := by
      apply Real.log_lt_log (by positivity)
      rw [one_div,inv_pow,inv_inv]
      exact lt_add_one _
    rw [Real.log_pow,Real.log_exp] at hx
    have hh := Nat.le_of_ceil_le (he.ge.trans h)
    have hcancel : c * (2 * ((N:ℝ)/c)) = 2*N := by field_simp
    push_cast at hx
    linarith only [hh,hcancel,hc,hn,mul_lt_mul_of_pos_left hx hc]
  · rw [if_neg h] at he
    apply h
    refine he.le.trans (Nat.ceil_le.mpr ?_)
    have hs := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
    norm_num
    linarith only [hn,mul_le_mul_of_nonneg_left hs hc.le]

end BanditRLProof.RL.BellmanRank
