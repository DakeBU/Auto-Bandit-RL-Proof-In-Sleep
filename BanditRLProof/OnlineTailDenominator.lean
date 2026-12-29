import BanditRLProof.OnlineTailShift

/-!
Orabona, arXiv 1912.13213v10, Lemma A.15, p. 297. Positivity, the top endpoint and the rational identity
that turns the bound for one index into the bound for its predecessor.
-/

noncomputable section

namespace BanditRL.OnlineBinomial

/-- The denominator in the backward induction for the upper half of a row. -/
def tailDenom (k n : ℝ) : ℝ := 2*k + tailShift k n

theorem denominator_form (k n : ℝ) :
    tailDenom k n = k - n/2 + Real.sqrt ((k - n/2)^2+n+1) - 1 := by
  unfold tailDenom tailShift
  rw [show 4*k^2 - 4*k*n + (n+2)^2 = 2^2*((k-n/2)^2+n+1) by ring,
    Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
  ring

theorem denominator_pos (k n : ℝ) (hn : 0 < n) (hk : n/2 ≤ k) :
    0 < tailDenom k n := by
  rw [denominator_form]
  have hs : 1 < Real.sqrt ((k-n/2)^2+n+1) := by
    rw [Real.lt_sqrt (by norm_num : (0:ℝ) ≤ 1)]
    nlinarith [sq_nonneg (k-n/2)]
  linarith

theorem denominator_top (n : ℝ) (hn : 0 ≤ n) : tailDenom n n = n := by
  rw [denominator_form,show (n-n/2)^2+n+1 = (n/2+1)^2 by ring,
    Real.sqrt_sq (by linarith)]
  ring

theorem tail_step :
  ∀ k n : ℝ, 0 < n → n/2 ≤ k → k ≤ n →
    0 < tailDenom k n ∧
    (n-k)/tailDenom (k+1) n + 1 ≥ (n-k)/(tailDenom k n + 2) + 1 ∧
    (n-k)/(tailDenom k n + 2) + 1 = k/tailDenom k n := by
  intro k n hn hk hkn
  have hp := denominator_pos k n hn hk
  refine ⟨hp,add_le_add_left ?_ _,?_⟩
  · apply div_le_div_of_nonneg_left (sub_nonneg.mpr hkn)
      (denominator_pos (k+1) n hn (by linarith))
    have ht := (shift_decrease n hn).1 (show k ≤ k+1 by linarith)
    unfold tailDenom
    linarith
  · have h2 : 0 < tailDenom k n + 2 := by linarith
    field_simp
    rw [denominator_form]
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ (k-n/2)^2+n+1)]

end BanditRL.OnlineBinomial
