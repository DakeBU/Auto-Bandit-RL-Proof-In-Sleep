import BanditRLProof.RL.ScalarProbe
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.ScalarProbeCanary

open BanditRLProof.RL.FixedPrior

theorem negative_probe : scalarAction (-3) (-3) 1 1 0 = -3 := by
  norm_num [scalarAction]

theorem signed_upper : scalarAction (-3) (-3) 1 1 (-1) = 1 := by
  norm_num [scalarAction]

theorem signed_lower : scalarAction (-3) (-3) 1 1 1 = -3 := by
  norm_num [scalarAction]

theorem both_positive : scalarAction 2 1 2 1 (-1) = 1 := by
  norm_num [scalarAction]

theorem both_negative : scalarAction (-2) (-2) (-1) 1 (-1) = -1 := by
  norm_num [scalarAction]

theorem singleton (s : ℝ) : scalarAction 0 0 0 1 s = 0 := by
  simp [scalarAction]

theorem future_unused (r q : ℕ → ℝ) :
    scalarAction 2 1 2 1 (rawBalance 1 r 0) = scalarAction 2 1 2 1 (rawBalance 1 q 0) :=
  observed_choice _ _ _ _ _ _ _ (by simp)

theorem exact_touch : rawBalance 1 (fun i => if i=0 then 1 else -1) 2 = 1 := by
  norm_num [rawBalance,stoppedAdd]

end Tests.ScalarProbeCanary
