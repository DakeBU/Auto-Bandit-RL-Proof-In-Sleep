import BanditRLProof.RL.StochasticBudget
import Tests.SmoothMoments
import Tests.StochasticGain
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace Tests.StochasticBudgetCanary

open BanditRLProof.PolicyGradient Tests.SmoothMomentsCanary Tests.StochasticGainCanary

open BanditRLProof.DiscountedRL

def positions (t : ℕ) := if t = 0 then start else nextPoint

theorem single_run : stochasticPrefix fairBit bowl (-1/2) positions (fun _ => toss) (1/2) 1 1 := by
  refine ⟨EventuallyEq.rfl,fun _ _ => measurable_of_finite _,?_⟩
  intro t ht
  obtain rfl : t = 0 := by omega
  exact ⟨measurable_of_finite _,step_link,hidden_mean,noise_one⟩

theorem empty_run : stochasticPrefix fairBit bowl (-1/2) positions (fun _ => toss) (1/2) 1 0 :=
  ⟨EventuallyEq.rfl,fun _ _ => measurable_of_finite _,fun _ ht => (Nat.not_lt_zero _ ht).elim⟩

theorem empty_budget : MemLp (positions 0) 2 fairBit :=
  (stochastic_budget fairBit (by norm_num) bowl_smooth (by norm_num : (0:ℝ) < 1/2)
    le_rfl _ _ _ 0 empty_run).1

theorem finish_integrable : Integrable (fun b => bowl (positions 1 b)) fairBit := by
  have h := (stochastic_budget fairBit (by norm_num) bowl_smooth (by norm_num : (0:ℝ) < 1/2)
    le_rfl _ _ _ 1 single_run).1
  exact smooth_integrable fairBit (by norm_num) bowl_smooth _ (measurable_of_finite _) h

end Tests.StochasticBudgetCanary
