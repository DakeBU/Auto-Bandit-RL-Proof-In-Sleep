import BanditRLProof.RL.ScalarProbe

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Separate the measurable decision from the sign used in the proof and bound regret on each round.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

theorem balance_measurable {Ω : Type*} [MeasurableSpace Ω] (b : ℝ) (r : ℕ → Ω → ℝ)
    (hr : ∀ t, Measurable (r t)) (i : ℕ) :
    Measurable (fun ω => rawBalance b (fun t => r t ω) i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih =>
    simp only [rawBalance,stoppedAdd]
    exact Measurable.ite (measurableSet_lt ih.abs measurable_const) (ih.add (hr i)) ih

theorem choice_measurable (a l h b : ℝ) :
    Measurable (scalarAction a l h b) := by
  unfold scalarAction
  exact Measurable.ite (measurableSet_lt measurable_id.abs measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_const
      (measurable_const.mul measurable_id)) measurable_const measurable_const)

theorem orient_value (m a : ℝ) :
    ∃ e : ℝ, |e| = 1 ∧ e*(m*a) = |m*a| := by
  rcases le_total 0 (m*a) with h|h
  · exact ⟨1,by norm_num,by rw [abs_of_nonneg h,one_mul]⟩
  · exact ⟨-1,by norm_num,by rw [abs_of_nonpos h,neg_one_mul]⟩

theorem reorient_step (b s z e : ℝ) (he : |e| = 1) :
    e * stoppedAdd b s z = stoppedAdd b (e*s) (e*z) := by
  simp only [stoppedAdd,abs_mul,he,one_mul]
  split <;> ring

theorem successful_choice (m a l h y b s e : ℝ)
    (hl : l ≤ y) (hh : y ≤ h) (ha : |y| ≤ |a|)
    (hal : |l| ≤ |a|) (hah : |h| ≤ |a|)
    (hb : 0 < b) (he : |e| = 1) (ho : e*(m*a) = |m*a|) (hs : b ≤ e*s) :
    m*y ≤ m * scalarAction a l h b s := by
  have hz : b ≤ |s| := by
    simpa [abs_mul,he] using hs.trans (le_abs_self (e*s))
  rw [scalarAction,if_neg (not_lt.mpr hz)]
  by_cases hma : m*a = 0
  · rcases mul_eq_zero.mp hma with h|h
    · simp [h]
    · subst a
      simp only [abs_zero,abs_nonpos_iff] at ha hal hah
      simp [ha,hal]
  have hsign : 0 < m*(a*s) := by
    have hsq : e^2 = 1 := by rw [← sq_abs e,he]; norm_num
    have hpos := mul_pos (abs_pos.mpr hma) (hb.trans_le hs)
    rw [← ho,show e*(m*a)*(e*s)=e^2*(m*(a*s)) by ring,hsq,one_mul] at hpos
    exact hpos
  split_ifs with h
  · have hm : 0 ≤ m := by
      by_contra! hm
      exact (not_le.mpr hsign) (mul_nonpos_of_nonpos_of_nonneg hm.le h.le)
    exact mul_le_mul_of_nonneg_left hh hm
  · have hm : m ≤ 0 := by
      by_contra! hm
      exact (not_le.mpr hsign) (mul_nonpos_of_nonneg_of_nonpos hm.le (le_of_not_gt h))
    exact mul_le_mul_of_nonpos_left hl hm

theorem choice_loss (m a l h y b s e : ℝ)
    (hl : l ≤ y) (hh : y ≤ h) (ha : |y| ≤ |a|)
    (hal : |l| ≤ |a|) (hah : |h| ≤ |a|)
    (hb : 0 < b) (he : |e| = 1) (ho : e*(m*a) = |m*a|) :
    m*y - m * scalarAction a l h b s ≤ lossCeiling b |m*a| (e*s) := by
  unfold lossCeiling
  split_ifs with ht
  · have hj : |scalarAction a l h b s| ≤ |a| := by
      unfold scalarAction
      split_ifs <;> first | assumption | exact le_rfl
    have hu : |m*y| ≤ |m*a| := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left ha (abs_nonneg _)
    have hv : |m*scalarAction a l h b s| ≤ |m*a| := by
      rw [abs_mul,abs_mul]
      exact mul_le_mul_of_nonneg_left hj (abs_nonneg _)
    linarith only [(abs_le.mp hu).2,(abs_le.mp hv).1]
  · have hs : b ≤ e*s := by
      push Not at ht
      rcases le_total 0 (e*s) with hp|hn
      · simpa [abs_of_nonneg hp] using ht.1
      · rw [abs_of_nonpos hn] at ht
        linarith [ht.1,ht.2]
    exact sub_nonpos.mpr (successful_choice m a l h y b s e hl hh ha hal hah hb he ho hs)

end BanditRLProof.RL.FixedPrior
