import BanditRLProof.OnlinePenaltyRates
import Tests.OnlinePenaltyTraining
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyRatesCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltyTrainingCanary

theorem zero_mean (x : ℝ) : empirical zeroCost x = 0 := by
  simp [empirical,zeroCost]

theorem zero_rates (μ : ℝ) (hm : 0 < μ) : penaltyGuarantee μ 0 zeroCost := by
  refine penalty_rates μ hm zeroCost ?_ (fun x => (zero_mean x).ge)
    (by simp [zero_mean]) zero_measurable zero_admissible 0 zero_support_bound
  rw [show empirical zeroCost = fun _ => 0 from funext zero_mean]
  exact continuous_const

theorem pure_square (x : ℝ) : empirical (penaltySample 2 zeroCost) x = x^2 := by
  norm_num [penalty_mean,zero_mean,Real.norm_eq_abs,sq_abs]

theorem zero_optimizer :
    ∃ u ∈ (penaltyBall (E := ℝ) 2).carrier, u = 0 ∧
    empirical (penaltySample 2 zeroCost) u =
      sInf (Set.range (empirical (penaltySample 2 zeroCost))) := by
  obtain ⟨u,hu,hm,hv,_⟩ := zero_rates 2 (by norm_num)
  refine ⟨u,hu,?_,hv⟩
  have h := hm 0
  rw [pure_square,pure_square] at h
  nlinarith [sq_nonneg u]

end Tests.OnlinePenaltyRatesCanary
