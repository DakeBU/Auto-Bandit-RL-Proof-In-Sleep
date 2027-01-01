import BanditRLProof.RL.StoppedRisk
import Tests.StoppedResidual
import Mathlib.Tactic

open MeasureTheory Filter Topology
noncomputable section
namespace Tests.StoppedRiskCanary

open BanditRLProof.RL.FixedPrior Tests.StoppedResidualCanary

theorem no_trials {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∑ _i ∈ Finset.range 0, ∫ _ω, (0:ℝ) ∂μ) ≤
       2*((1:ℝ)+1)+(↑(0:ℕ):ℝ)*(2*1*Real.exp (-1*1)) := by
  exact stopped_risk μ 0 1 1 (by norm_num) (by norm_num) le_rfl
    (fun _ _ => 0) (fun _ _ => 0) (fun _ _ => 0)
    (by simp) (by simp) (by simp) (by simp)
    (fun _ _ => integrable_const _) (fun _ _ => integrable_const _)
    (by simp) (by simp) (by simp) (by simp) (by simp)

theorem positive_drift {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] :
    (∑ _i ∈ Finset.range 1, ∫ _ω, (1:ℝ) ∂μ) ≤
      2*((1:ℝ)+1)+(↑(1:ℕ):ℝ)*(2*(1/2)*Real.exp (-(1/2)*1)) := by
  exact stopped_risk μ 1 1 (1/2) (by norm_num) (by norm_num) (by norm_num)
    (fun i _ => (i:ℝ)/2) (fun _ _ => 1/2) (fun _ _ => 1)
    (by simp) (by norm_num) (by norm_num [stoppedAdd]) (by norm_num [lossCeiling])
    (fun _ _ => integrable_const _) (fun _ _ => integrable_const _)
    (fun _ _ => integrable_const _) (fun _ _ => integrable_const _) (fun _ _ => integrable_const _)
    (by norm_num [testResidual]) (by norm_num [testResidual])

theorem half_exponential :
    Real.exp (-(1/2:ℝ)*stoppedAdd 1 0 (1/2)) ≤
      Real.exp (-(1/2:ℝ)*0) - (1/2)*(Real.exp (-(1/2:ℝ)*0)*testResidual 1 (1/2) 0 (1/2)) :=
  residual_exponential 1 0 (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)

theorem square_at_one (x : ℝ) :
    2*((1:ℝ)/10000+1)+(↑((1:ℕ)^2):ℝ)*(2*x*Real.exp (-x*((1:ℝ)/10000))) ≤
    2*((1:ℝ)/10000+1)+2*1*errorCharge 1 x := by
  have h := square_conversion 1 x _ (le_refl _)
  push_cast at h ⊢
  exact h

end Tests.StoppedRiskCanary
