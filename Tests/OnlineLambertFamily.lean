import BanditRLProof.OnlineLambertFamily

open Filter
open scoped NNReal
open BanditRL.OnlineConvex

namespace Tests.OnlineLambertFamilyCanary

theorem unit_shift (x : ℝ≥0) :
    (lambertW x : ℝ) ≤ Real.log ((x:ℝ)+1) := by
  have he : 1/Real.exp 1 < 1 :=
    (div_lt_one (Real.exp_pos 1)).mpr (Real.one_lt_exp_iff.mpr one_pos)
  simpa using lambert_family x 1 he

theorem boundary_excluded : 1 + Real.log (1 / Real.exp 1) = 0 := by
  rw [one_div,Real.log_inv,Real.log_exp,add_neg_cancel]

end Tests.OnlineLambertFamilyCanary
