import BanditRLProof.RL.ScalarDrift
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.ScalarDriftCanary

open BanditRLProof.RL.FixedPrior

theorem not_active : driftWeight 1 (-1) 1 1 = 0 := by
  norm_num [driftWeight]

theorem interior : driftWeight 1 (-1) 1 0 = -1 := by
  norm_num [driftWeight]

theorem centered_test : driftWeight 1 (-1) 0 (1/2) = -1 := by
  norm_num [driftWeight]

theorem actual_mean {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (m a l h b : ℝ) (S : Ω → ℝ) :
    observedMean μ m a l h b S (fun ω => m*scalarAction a l h b (S ω)) := by
  intro f _ _
  simp

theorem drift_mismatch {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] :
    ¬ observedMean μ 1 1 0 1 1 (fun _ => 0) (fun _ => 0) := by
  intro H
  have h := (H (fun _ => 1) measurable_const ⟨1,fun _ => by norm_num⟩).2
  norm_num [scalarAction] at h

theorem two_signs :
    Real.exp (-(1:ℝ)*((-1)*0))*testResidual 1 |(1/4)*(-3)| ((-1)*0) ((-1)*1) =
      driftWeight 1 (-1) 1 0 * (1-(1/4)*scalarAction (-3) (-3) 1 1 0) :=
  tested_identity _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)

end Tests.ScalarDriftCanary
