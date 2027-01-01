import BanditRLProof.OnlineTailShift

open BanditRL.OnlineBinomial

namespace Tests.OnlineTailShiftCanary

theorem all_real : tailShift 0 1 ≤ tailShift (-1) 1 :=
  (shift_decrease 1 one_pos).1 (by norm_num)

theorem at_half (n : ℝ) (hn : 0 < n) :
    HasDerivAt (fun x => tailShift x n) (-1) (n/2) := by
  have h := (shift_decrease n hn).2 (n/2)
  rw [show 2 * (n/2) - n = 0 by ring,zero_div,zero_sub] at h
  exact h

end Tests.OnlineTailShiftCanary
