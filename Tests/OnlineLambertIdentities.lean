import BanditRLProof.OnlineLambertIdentities

open Filter
open scoped NNReal
open BanditRL.OnlineConvex

namespace Tests.OnlineLambertIdentitiesCanary

theorem unit_score : 0 < (lambertW 1 : ℝ) :=
  (lambert_identities 1 one_pos).1

theorem unit_power (x : ℝ≥0) (hx : 0 < x) :
    (1/2:ℝ) * Real.log (Real.exp 1 * x) ≤ (lambertW x : ℝ) := by
  simpa [one_add_one_eq_two] using (lambert_powers x 1 hx one_pos).2

end Tests.OnlineLambertIdentitiesCanary
