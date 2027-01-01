import BanditRLProof.Algorithms.KLUCBBernoulli
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.FieldSimp

/-!
Orabona, arXiv 1912.13213v10, Lemma A.17, pp. 297–298. Reuse the Bernoulli divergence for the
interior entropy factor and evaluate the upper endpoint separately.
-/

open BanditRLProof.KLUCB

noncomputable section

namespace BanditRL.OnlineBinomial

theorem entropy_power :
  ∀ n k : ℕ, 1 ≤ k → k < n →
    let j := n - k
    let p := (k:ℝ)/n
    ((n:ℝ)/k)^k * ((n:ℝ)/j)^j =
      2^n * Real.exp (-(n:ℝ) * bernoulliKLCore p (1/2)) := by
  intro n k hk hkn j p
  have hn : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hk' : 0 < (k:ℝ) := by positivity
  have hj : 0 < (j:ℝ) := by exact_mod_cast (Nat.sub_pos_of_lt hkn)
  have hj' : (j:ℝ) = (n:ℝ) - k := Nat.cast_sub hkn.le
  have hq : 1-p = (j:ℝ)/n := by rw [hj'];unfold p;field_simp
  have hf (t : ℝ) (ht : 0 < t) :
      Real.log (t/n/(1/2)) = Real.log t - Real.log n + Real.log 2 := by
    rw [Real.log_div (by positivity) (by positivity),Real.log_div ht.ne' hn.ne',
      one_div,Real.log_inv,sub_neg_eq_add]
  apply Real.log_injOn_pos (Set.mem_Ioi.mpr (by positivity)) (Set.mem_Ioi.mpr (by positivity))
  rw [Real.log_mul (by positivity) (by positivity),Real.log_mul (by positivity) (by positivity),
    Real.log_pow,Real.log_pow,Real.log_pow,Real.log_exp,Real.log_div hn.ne' hk'.ne',
    Real.log_div hn.ne' hj.ne',bernoulliKLCore,hq,show (1:ℝ)-1/2=1/2 by norm_num]
  unfold p
  rw [hf _ hk',hf _ hj]
  field_simp
  rw [hj']
  ring

theorem entropy_top :
  ∀ n : ℕ, Real.exp (-(n:ℝ) * bernoulliKLCore 1 (1/2)) = (1/2:ℝ)^n := by
  intro n
  have h : bernoulliKLCore 1 (1/2) = Real.log 2 := by
    norm_num [bernoulliKLCore]
  rw [h,neg_mul,Real.exp_neg,Real.exp_nat_mul,Real.exp_log (by norm_num),one_div,inv_pow]

end BanditRL.OnlineBinomial
