import BanditRLProof.OnlineTunedRate
import Tests.OnlineHorizonTilt
import Mathlib.Tactic

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace Tests.OnlineTunedRateCanary

open BanditRL.OnlineLower Tests.OnlineHorizonTiltCanary

theorem origin_empty (g : ℕ → ℝ) :
    linearCost (tiltPair 2 1 (horizonTilt 3 2)) g 0 0 ≤ 1 :=
  (horizon_guarantee 3 (by decide) 2 1 (by norm_num) (by norm_num)).1 g 0 (by simp)

theorem past_target :
    linearCost (tiltPair 1 1 (horizonTilt 2 1)) (fun _ => -1) 0 13 ≤ 1 :=
  (horizon_guarantee 2 (by decide) 1 1 (by norm_num) (by norm_num)).1 _ 13 (by simp)

theorem opposite_costs (g : ℕ → ℝ) (hg : ∀ i < 7, ‖g i‖ ≤ 2) :
    let A := tiltPair 2 3 (horizonTilt 7 2)
    linearCost A g (-3) 7 ≤ tunedRate 7 3 2 3 ∧
      linearCost A g 3 7 ≤ tunedRate 7 3 2 3 := by
  have h := (horizon_guarantee 7 (by decide) 2 3 (by norm_num) (by norm_num)).2 g hg
  constructor
  · simpa using h (-3) (by norm_num)
  · simpa using h 3 (by norm_num)

theorem equal_magnitude (n : ℕ) (L ε u : ℝ) :
    tunedRate n (abs u) L ε = tunedRate n (abs (-u)) L ε := by
  rw [abs_neg]

theorem two_unit :
    tunedRate 2 1 1 2 =
      2 + 1/horizonTilt 2 1 * (Real.log 2 - Real.log (Real.log 2)/2 - 1) := by
  rw [← tuned_bound 2 (by decide) 1 1 2 (by norm_num) (by norm_num) (by norm_num),
    horizon_discount 2 (by decide) 1 (by norm_num),
    horizon_charge 2 (by decide) 1 1 2 (by norm_num) (by norm_num) (by norm_num)]
  rw [show (2 * 1 * 1 / 2 : ℝ) = 1 by norm_num, Real.log_one]
  push_cast
  rw [show (Real.log 2/2 + (Real.log 2/2 - Real.log (Real.log 2)/2 + 0)) =
    Real.log 2 - Real.log (Real.log 2)/2 by ring]

end Tests.OnlineTunedRateCanary
