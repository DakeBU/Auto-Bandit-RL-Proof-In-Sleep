import BanditRLProof.RL.ScalarRiskIntegral
import Tests.ScalarComparator
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarRiskIntegralCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarComparatorCanary

theorem no_observations (K : Kernel ℝ ℝ) (m : ℝ) (r : ℕ → ℝ → ℝ) :
    scalarRisk K 1 (-1) 1 1 r 0 m = 0 := by
  simp [scalarRisk,pathRegret]

theorem worst_round (K : Kernel ℝ ℝ) [IsMarkovKernel K] :
    scalarRisk K 1 (-1) 1 1 (fun _ _ => -1) 1 (-1) = 2 := by
  norm_num [scalarRisk,pathRegret,scalarAction,beforeSum,rawBalance,bestEnd]

theorem path_at_cap (ω : ℝ) :
    |pathRegret (-1) 1 (-1) 1 1 (-1) (fun _ _ => -1) 1 ω| = 2 := by
  norm_num [pathRegret,scalarAction,beforeSum,rawBalance]

theorem full_joint (n : ℕ) :
    Measurable (fun p : ℝ × ℝ =>
      pathRegret p.1 1 (-1) 1 2 (bestEnd (-1) 1 p.1) (fun _ => id) n p.2) :=
  joint_path_measurable _ _ _ _ _ (fun _ => measurable_id) _

theorem risk_with_dirac (n : ℕ) :
    Measurable (scalarRisk (Kernel.deterministic id measurable_id)
      1 (-1) 1 2 (fun _ => id) n) :=
  scalar_risk_measurable _ _ _ _ _ _ (fun _ => measurable_id) _

theorem unbounded_parameter (K : Kernel ℝ ℝ) [IsMarkovKernel K] (n : ℕ)
    (π : Measure ℝ) [IsProbabilityMeasure π] :
    Integrable (scalarRisk K 0 0 0 3 (fun _ => id) n) π :=
  scalar_risk_integrable _ {(0:ℝ)} _ _ _ _ (by simp) (by simp) (by simp) π
    (by simp) _ (fun _ => measurable_id) _

end Tests.ScalarRiskIntegralCanary
