import BanditRLProof.RL.LinUCBScale

open MeasureTheory Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB

namespace Tests.LinUCBScaleCanary

theorem tenth_floor : initial (1/10) < 1 := by
  unfold initial
  linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 8 by norm_num)]

theorem tenth_choice : chosen (1/10) 1 ∧ ¬chosen (1/10) 0 := by
  have h := (one_choice (1/10) (by norm_num)).2.1
  rw [h, h]
  norm_num

theorem exact_reward :
    (∫ w, Real.exp (5 * (paid 1 w - signal 1)) ∂(Measure.dirac ())) ≤ 1 := by
  simpa using (no_noise 1 (Or.inr rfl)).2.2 5 0 le_rfl

end Tests.LinUCBScaleCanary
