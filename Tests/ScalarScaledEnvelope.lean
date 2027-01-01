import BanditRLProof.RL.ScalarScaledEnvelope
import Tests.ScalarRootIndex
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ProbabilityTheory
noncomputable section
namespace Tests.ScalarScaledEnvelopeCanary

open BanditRLProof.RL.FixedPrior Tests.ScalarRootIndexCanary

theorem zero_probe (m : ℝ) (δ : ℝ) (k : ℕ) :
    scaledEnvelope 0 δ k m = δ/2 + 2/k := by
  simp [scaledEnvelope,charge_zero]

theorem zero_parameter (a δ : ℝ) (k : ℕ) :
    scaledEnvelope a δ k 0 = δ/2 + 2/k := by
  simp [scaledEnvelope,charge_zero]

theorem tail_integrable (π : Measure ℝ) [IsProbabilityMeasure π] :
    Integrable (scaledEnvelope (-2) (1/2500) 16) π :=
  scaled_integrable π (-2) (1/2500) (by norm_num) 16

theorem exact_half (π : Measure ℝ) [IsProbabilityMeasure π] (a : ℝ) :
    Tendsto (fun k : ℕ => ∫ m, scaledEnvelope a (1/2500) k m ∂π) atTop (𝓝 (1/5000)) := by
  convert scaled_average π a (1/2500) (by norm_num) using 2
  norm_num

theorem zero_charge_integrable (π : Measure ℝ) [IsProbabilityMeasure π] :
    Integrable (fun m : ℝ => errorCharge 0 (2500*1*|m*(-2)|)) π :=
  scaled_charge_integrable π (-2) 1 (by norm_num) 0

end Tests.ScalarScaledEnvelopeCanary
