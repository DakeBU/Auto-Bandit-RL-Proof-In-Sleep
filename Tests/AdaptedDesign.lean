import BanditRLProof.RL.AdaptedDesign

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL
open BanditRLProof.RL.AdaptedDesign

namespace Tests.AdaptedDesignCanary

theorem first_round (w : Bool × Bool) :
    (paired 1 w)^2 / energy 1 w ≤ ceilingAt (energy 1 w) := by
  have h : energy 1 w = 3 ∧ paired 1 w = 1 := by
    rcases w with ⟨a,b⟩
    cases a <;> norm_num [energy,paired,direction,draw]
  rw [h.1,h.2]
  have hs : (6:ℝ)/5 ≤ Real.sqrt (3/2) :=
    (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have hh : 6/5 ≤ Real.sqrt (3/2) / (24/25) := (le_div_iff₀ (by norm_num)).mpr (by linarith)
  have hi := Real.log_le_log (by norm_num) hh
  have hl := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 6/5)
  unfold ceilingAt
  rw [← Real.sqrt_div (by norm_num : (0:ℝ) ≤ 3)]
  linarith

theorem mixed_signs :
    paired 2 (true,false) = 2 ∧ draw 0 (true,false) + draw 1 (true,false) = 0 ∧
      ceilingAt (energy 2 (true,false)) < 1 := by
  rw [(excess (true,false)).1]
  exact ⟨(excess _).2.1,by norm_num [draw],threshold⟩

theorem frozen_after_two (w : Bool × Bool) (k : ℕ) :
    energy (k+2) w = 4 ∧ paired (k+2) w = 2 := by
  induction k with
  | zero => exact ⟨(excess w).1,(excess w).2.1⟩
  | succ k ih =>
    rw [show k.succ + 2 = (k+2)+1 by omega]
    simpa [energy,paired,Finset.sum_range_succ,direction,draw] using ih

end Tests.AdaptedDesignCanary
