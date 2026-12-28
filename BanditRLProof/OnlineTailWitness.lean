import BanditRLProof.OnlineSignTails

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5 and Appendix A.17, pp. 54–55.
Transfer the fair binomial lower bound to a finite set and choose a tape meeting both the imbalance requirement and the payoff cap.
-/

open Finset MeasureTheory ProbabilityTheory BanditRLProof.KLUCB BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineBinomial

theorem upper_signs_mass (m q : ℕ) :
    ((upperSigns m q).card:ℝ) / 2^(2*m) =
      (fairBinomial (2*m)).real {k | m+q ≤ k} := by
  let P := fairBinomial (2*m)
  letI : IsProbabilityMeasure P := by
    unfold P fairBinomial
    exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  have mass := fair_tail_sum P id (2*m) (m+q) HasLaw.id
  rw [upper_signs_card, div_eq_mul_inv]
  rw [mul_comm]
  simpa only [id_eq, one_div, inv_pow] using mass.symm

theorem upper_signs_lower (m q : ℕ) (hm : 1 ≤ m) (h : q ≤ m) :
    let n : ℝ := 2*(m:ℝ)
    (1/3:ℝ) * (1/(2*(q:ℝ)/Real.sqrt n+1)) *
      Real.exp (-n * bernoulliKLCore (1/2+(q:ℝ)/n) (1/2)) ≤
        ((upperSigns m q).card:ℝ) / 2^(2*m) := by
  intro n
  rw [upper_signs_mass]
  let P := fairBinomial (2*m)
  letI : IsProbabilityMeasure P := by
    unfold P fairBinomial
    exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable
  rcases h.eq_or_lt with eq | lt
  · subst q
    rw [← two_mul]
    exact (fair_top P id m hm HasLaw.id).2.2.le
  · obtain ⟨ha, hb⟩ := fair_interior P id m q hm lt HasLaw.id
    exact hb.trans ha

theorem outer_signs_capacity (m q : ℕ) (hm : 1 ≤ m) (hq : 0 < q) (h : q ≤ m) :
    let n : ℝ := 2*(m:ℝ)
    (2:ℝ)^(2*m) ≤ ((outerSigns m q).card:ℝ) *
      (3/2 * (2*(q:ℝ)/Real.sqrt n+1) * Real.exp (n * bernoulliKLCore (1/2+(q:ℝ)/n) (1/2))) := by
  intro n
  let A := 2*(q:ℝ)/Real.sqrt n+1
  let K := bernoulliKLCore (1/2+(q:ℝ)/n) (1/2)
  have ha : 0 < A := by dsimp [A]; positivity
  have he : 0 < Real.exp (n*K) := Real.exp_pos _
  have lo : (1/3:ℝ) * (1/A) * Real.exp (-n*K) ≤
      ((upperSigns m q).card:ℝ) / 2^(2*m) := upper_signs_lower m q hm h
  rw [neg_mul, Real.exp_neg] at lo
  rw [outer_signs_card m q hq, Nat.cast_mul, Nat.cast_ofNat]
  change (2:ℝ)^(2*m) ≤ 2 * ((upperSigns m q).card:ℝ) * (3/2 * A * Real.exp (n*K))
  field_simp at lo
  linarith only [lo]

theorem outer_signs_witness (m q : ℕ) (hm : 1 ≤ m) (hq : 0 < q) (h : q ≤ m)
    (ε : ℝ) (he : 0 ≤ ε) (F : (Fin (2*m) → Bool) → ℝ) (hf : ∀ w, 0 ≤ F w)
    (hs : (∑ w, F w) ≤ (2:ℝ)^(2*m) * ε) :
    let n : ℝ := 2*(m:ℝ)
    ∃ w : Fin (2*m) → Bool, 2*(q:ℝ) ≤ |∑ i, signedOutcome (w i)| ∧
      F w ≤ 3*ε/2 * (2*(q:ℝ)/Real.sqrt n+1) * Real.exp (n * bernoulliKLCore (1/2+(q:ℝ)/n) (1/2)) := by
  intro n
  let C := (3/2:ℝ) * (2*(q:ℝ)/Real.sqrt n+1) * Real.exp (n * bernoulliKLCore (1/2+(q:ℝ)/n) (1/2))
  have cap : (2:ℝ)^(2*m) ≤ ((outerSigns m q).card:ℝ) * C := outer_signs_capacity m q hm hq h
  have nonempty : (outerSigns m q).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, card_empty, Nat.cast_zero, zero_mul] at cap
    exact not_le.mpr (by positivity) cap
  have small : ∃ w ∈ outerSigns m q, F w ≤ C*ε := by
    by_contra! bad
    have high := sum_lt_sum_of_nonempty nonempty bad
    rw [sum_const, nsmul_eq_mul, ← mul_assoc] at high
    have up := (sum_le_univ_sum_of_nonneg (s := outerSigns m q) hf).trans hs
    exact (not_le.mpr high) (up.trans (mul_le_mul_of_nonneg_right cap he))
  obtain ⟨w, hw, hF⟩ := small
  refine ⟨w, (mem_filter.mp hw).2, hF.trans_eq ?_⟩
  unfold C
  ring

end BanditRL.OnlineBinomial
