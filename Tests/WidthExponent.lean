import BanditRLProof.RL.WidthExponent

open BanditRLProof.RL.LinUCB
open BanditRLProof.RL.BellmanRank

namespace Tests.WidthExponentCanary

theorem width_in_one_dimension :
    let T := rankRounds 1 1 1 1 1
    let a := logAverage 1 1 T (rankRidge 1 1 1) 1
    (T:ℝ)*(Real.exp a - 1) ≤ 8*rankLog 1 1 1 1 1 := by
  simpa using (width_exponent 1 1 1 1 1 Nat.one_pos Nat.one_pos le_rfl le_rfl zero_lt_one).2.2.2

theorem nonnegative_width (H d : ℕ) (hh : 0 < H) (hd : 0 < d) :
    0 ≤ Real.exp (logAverage H d (rankRounds H d 1 1 1) (rankRidge 1 1 1) 1) - 1 :=
  sub_nonneg.mpr (Real.one_le_exp_iff.mpr
    (width_exponent H d 1 1 1 hh hd le_rfl le_rfl zero_lt_one).1)

end Tests.WidthExponentCanary
