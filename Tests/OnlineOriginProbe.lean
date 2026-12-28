import BanditRLProof.OnlineOriginProbe
import Tests.OnlineOriginCost
import Mathlib.Tactic

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace Tests.OnlineOriginProbeCanary

open BanditRL.OnlineOrigin Tests.OnlineOriginCostCanary

theorem negative_probe : probeDirection 2 (-7:ℝ) = -2 := by
  norm_num [probeDirection,Real.norm_eq_abs]

theorem positive_probe : probeDirection 2 (7:ℝ) = 2 := by
  norm_num [probeDirection,Real.norm_eq_abs]

theorem zero_probe : probeDirection 2 (0:EuclideanSpace ℝ (Fin 3)) = 0 := by
  simp [probeDirection]

theorem three_coordinates (x : EuclideanSpace ℝ (Fin 3)) :
    ‖probeDirection 2 x‖ ≤ 2 ∧ inner ℝ (probeDirection 2 x) x = 2 * ‖x‖ :=
  probe_spec 2 (by norm_num) x

theorem spent (x : ℝ) (hx : 2 * ‖x‖ ≤ 0) : x = 0 := by
  simpa using (rescale_action 2 (by norm_num) x 0 hx).1

theorem tight_fraction :
    (3:ℝ) = (6:ℝ) • ((6:ℝ)⁻¹ • (3:ℝ)) ∧ ‖(6:ℝ)⁻¹ • (3:ℝ)‖ ≤ (1:ℝ)/2 :=
  rescale_action 2 (by norm_num) 3 6 (by norm_num [Real.norm_eq_abs])

end Tests.OnlineOriginProbeCanary
