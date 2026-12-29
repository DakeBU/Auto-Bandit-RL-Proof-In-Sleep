import BanditRLProof.OnlineTailDenominator

/-!
Orabona, arXiv 1912.13213v10, Lemma A.15, pp. 296–297. Backward induction for both odd and even n.
The test n ≤ 2k expresses the exact upper-half condition.
-/

noncomputable section

namespace BanditRL.OnlineBinomial

/-- Sum of a binomial row from k through n, inclusive, in the reals. -/
def chooseTail (n k : ℕ) : ℝ := ∑ i ∈ Finset.Icc k n, (n.choose i : ℝ)

theorem choose_split (n k : ℕ) (hk : k ≤ n) :
    chooseTail n k = (n.choose k : ℝ) + chooseTail n (k+1) := by
  have h : insert k (Finset.Icc (k+1) n) = Finset.Icc k n :=
    Finset.insert_Icc_succ_left_eq_Icc hk
  unfold chooseTail
  rw [← h,Finset.sum_insert (by simp)]

theorem choose_upper_tail :
  ∀ n k : ℕ, 1 ≤ n → n ≤ 2*k → k ≤ n →
    (n.choose k : ℝ) * ((k:ℝ) / (2*(k:ℝ) + tailShift k n)) ≤ chooseTail n k := by
  intro n k hn hk hkn
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  change (n.choose k : ℝ) * ((k:ℝ) / tailDenom k n) ≤ _
  revert hk
  induction hkn using Nat.decreasingInduction with
  | self =>
    intro _
    rw [denominator_top _ hn'.le,div_self hn'.ne']
    simp [chooseTail]
  | of_succ k h ih =>
    intro hk
    have hk' : (n:ℝ)/2 ≤ k := by
      have ht : (n:ℝ) ≤ 2*k := by exact_mod_cast hk
      linarith
    have hs := tail_step k n hn' hk' (by exact_mod_cast h.le)
    have hcoeff : (n.choose (k+1):ℝ) * ((k:ℝ)+1) = (n.choose k:ℝ) * ((n:ℝ)-k) := by
      rw [← Nat.cast_sub h.le]
      exact_mod_cast Nat.choose_succ_right_eq n k
    have hi := ih (by omega)
    rw [Nat.cast_add,Nat.cast_one] at hi
    rw [choose_split _ _ h.le]
    calc
      _ ≤ (n.choose k : ℝ) * (((n:ℝ)-k) / tailDenom ((k:ℝ)+1) n + 1) := by
        rw [← hs.2.2]
        exact mul_le_mul_of_nonneg_left hs.2.1 (by positivity)
      _ = (n.choose k : ℝ) + (n.choose (k+1) : ℝ) * (((k:ℝ)+1) / tailDenom ((k:ℝ)+1) n) := by
        rw [mul_add,mul_one,← mul_div_assoc,← hcoeff,mul_div_assoc,add_comm]
      _ ≤ _ := add_le_add_right hi _

end BanditRL.OnlineBinomial
