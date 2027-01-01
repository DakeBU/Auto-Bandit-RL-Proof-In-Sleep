import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Orabona, arXiv 1912.13213v10, Proof of Lemma A.17, p. 298. Prove both strict factorial inequalities
for positive n and the strict numerical estimate used for the final constant.
-/

noncomputable section

namespace BanditRL.OnlineBinomial

theorem stirling_strict (n : ℕ) (hn : 1 ≤ n) :
    Real.sqrt Real.pi < Stirling.stirlingSeq n ∧
    Stirling.stirlingSeq n ≤ Real.exp 1 / Real.sqrt 2 := by
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  have hs := Stirling.log_stirlingSeq_diff_hasSum j
  have hdiff := hs.summable.tsum_pos (fun i => by positivity) 0 (by positivity)
  rw [hs.tsum_eq,sub_pos,Real.log_lt_log_iff (Stirling.stirlingSeq'_pos (j+1))
    (Stirling.stirlingSeq'_pos j)] at hdiff
  refine ⟨lt_of_le_of_lt (Stirling.sqrt_pi_le_stirlingSeq (by omega)) hdiff,?_⟩
  rw [← Stirling.stirlingSeq_one]
  exact Stirling.stirlingSeq'_antitone (Nat.zero_le j)

theorem stirling_first :
    Real.exp 1 / Real.sqrt 2 < Real.exp (1/12) * Real.sqrt Real.pi := by
  rw [div_lt_iff₀ (by positivity),mul_assoc,← Real.sqrt_mul Real.pi_pos.le,
    ← div_lt_iff₀' (Real.exp_pos _),← Real.exp_sub]
  apply lt_of_pow_lt_pow_left₀ 12 (by positivity)
  rw [← Real.exp_nat_mul,show (12:ℕ) = 2*6 from rfl, pow_mul,
    Real.sq_sqrt (by positivity)]
  rw [show ((↑(2*6:ℕ):ℝ)*(1-1/12)) = (↑(11:ℕ):ℝ)*1 by norm_num,Real.exp_nat_mul]
  refine (pow_lt_pow_left₀ Real.exp_one_lt_d9 (Real.exp_pos _).le (by decide : (11:ℕ) ≠ 0)).trans ?_
  refine lt_trans ?_ (pow_lt_pow_left₀
    (mul_lt_mul_of_pos_right Real.pi_gt_d2 (by norm_num : (0:ℝ) < 2))
    (by norm_num) (by decide : (6:ℕ) ≠ 0))
  norm_num

theorem factorial_bounds :
  ∀ n : ℕ, 1 ≤ n →
    let L := Real.sqrt (2 * Real.pi * n) * ((n:ℝ)/Real.exp 1)^n
    L < (n.factorial:ℝ) ∧ (n.factorial:ℝ) < Real.exp (1/12) * L := by
  intro n hn L
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  let r := Real.sqrt (2*(n:ℝ)) * ((n:ℝ)/Real.exp 1)^n
  have hr : 0 < r := by unfold r;positivity
  have hL : L = Real.sqrt Real.pi * r := by
    unfold L r
    rw [← mul_assoc,← Real.sqrt_mul Real.pi_pos.le]
    ring_nf
  obtain ⟨hl,hu⟩ := stirling_strict n hn
  rw [hL,← mul_assoc (Real.exp _) _ r]
  exact ⟨(lt_div_iff₀ hr).mp hl,(div_lt_iff₀ hr).mp (hu.trans_lt stirling_first)⟩

theorem third_margin :
  1/3 < 1 / (Real.exp (1/6) * Real.sqrt (2 * Real.pi)) := by
  rw [one_div_lt_one_div (by norm_num) (by positivity)]
  apply lt_of_pow_lt_pow_left₀ 6 (by norm_num)
  rw [mul_pow,← Real.exp_nat_mul,show (↑(6:ℕ):ℝ)*(1/6) = 1 by norm_num,
    show (6:ℕ) = 2*3 from rfl,pow_mul,Real.sq_sqrt (by positivity)]
  have hp := mul_lt_mul_of_pos_left Real.pi_lt_d2 (by norm_num : (0:ℝ) < 2)
  refine lt_trans (mul_lt_mul_of_pos_right Real.exp_one_lt_d9 (by positivity)) ?_
  refine lt_trans (mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hp (by positivity)
    (by decide : (3:ℕ) ≠ 0)) (by norm_num)) ?_
  norm_num

end BanditRL.OnlineBinomial
