import BanditRLProof.RL.StochasticGain
import Tests.SmoothMoments
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace Tests.StochasticGainCanary

open BanditRLProof.PolicyGradient Tests.SmoothMomentsCanary

open BanditRLProof.DiscountedRL

theorem trivial_information : MeasurableSpace.comap start inferInstance = ⊥ :=
  MeasurableSpace.comap_const _

theorem hidden_mean :
    fairBit[toss | MeasurableSpace.comap start inferInstance] =ᵐ[fairBit]
      fun b => gradient bowl (start b) := by
  have hi : (∫ b, toss b ∂fairBit) = 1 := by
    rw [integral_fintype Integrable.of_finite]
    norm_num [fair_mass,toss,Fintype.sum_bool]
  simp only [initial_gradient,trivial_information,condExp_bot,hi]
  exact EventuallyEq.rfl

theorem noise_one :
    noiseBound fairBit (MeasurableSpace.comap start inferInstance)
      (fun b => toss b - gradient bowl (start b)) 1 := by
  have h (b : Bool) : ‖toss b - gradient bowl (start b)‖^2 = 1 := by
    rw [initial_gradient]
    cases b <;> norm_num [toss,Real.norm_eq_abs]
  unfold noiseBound
  simp only [h,one_pow,trivial_information,condLExp_const bot_le]
  exact EventuallyLE.rfl

theorem step_link :
    nextPoint =ᵐ[fairBit] fun b => start b + (1/2:ℝ) • toss b := EventuallyEq.rfl

theorem propagated : MemLp nextPoint 2 fairBit :=
  (stochastic_gain fairBit (by norm_num) bowl_smooth start toss nextPoint measurable_const
    (measurable_of_finite _) start_second (measurable_of_finite _)
    step_link hidden_mean noise_one).1

theorem step_estimate :
    (1/2:ℝ) / 2 * (∫ b, ‖gradient bowl (start b)‖^2 ∂fairBit) ≤
      (∫ b, bowl (nextPoint b) ∂fairBit) - (∫ b, bowl (start b) ∂fairBit) +
        2 * (1/2:ℝ)^2 / 2 * 1^2 :=
  (expected_ascent fairBit (by norm_num) bowl_smooth (by norm_num : (0:ℝ) < 1/2)
    le_rfl start toss nextPoint measurable_const (measurable_of_finite _) start_second
    (measurable_of_finite _) step_link hidden_mean noise_one).2

theorem sharp_step :
    (1/2:ℝ) / 2 * (∫ b, ‖gradient bowl (start b)‖^2 ∂fairBit) =
      (∫ b, bowl (nextPoint b) ∂fairBit) - (∫ b, bowl (start b) ∂fairBit) +
        2 * (1/2:ℝ)^2 / 2 * 1^2 := by
  have h (b : Bool) : bowl (nextPoint b) = -(1/4) := by
    cases b <;> norm_num [nextPoint,start,toss,bowl]
  simp only [initial_gradient]
  simp only [h,start,integral_const,probReal_univ,one_smul]
  norm_num [bowl]

end Tests.StochasticGainCanary
