import BanditRLProof.OnlineLambertLimit

open Filter
open scoped NNReal
open BanditRL.OnlineConvex

namespace Tests.OnlineLambertLimitCanary

theorem eventually_large (b : ℝ) : ∀ᶠ x : ℝ≥0 in atTop, b < (lambertW x : ℝ) :=
  lambert_unbounded.eventually (eventually_gt_atTop b)

theorem eventual_ratio :
    ∀ᶠ x : ℝ≥0 in atTop, (9/10:ℝ) < (lambertW x : ℝ) / Real.log x :=
  lambert_limit.eventually (lt_mem_nhds (by norm_num : (9/10:ℝ) < 1))

end Tests.OnlineLambertLimitCanary
