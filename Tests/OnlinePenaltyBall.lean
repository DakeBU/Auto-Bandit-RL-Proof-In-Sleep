import BanditRLProof.OnlinePenaltyBall
import Tests.OnlinePenaltyMean
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyBallCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltyMeanCanary

theorem unit_interval (x : ℝ) :
    x ∈ (penaltyBall (E := ℝ) 2).carrier ↔ |x| ≤ 1 := by
  norm_num [penalty_membership,Real.norm_eq_abs]

theorem zero_inside (μ : ℝ) : (0 : ℝ) ∈ (penaltyBall (E := ℝ) μ).carrier :=
  penalty_start μ

theorem tie_on_boundary : (1 : ℝ) ∈ (penaltyBall (E := ℝ) 2).carrier :=
  penalty_sublevel 2 (by norm_num) dataPair paired_nonnegative paired_zero.le 1
    (by rw [penalty_once,paired_start])

theorem two_outside : (2 : ℝ) ∉ (penaltyBall (E := ℝ) 2).carrier := by
  norm_num [unit_interval]

theorem zero_penalty_exception :
    empirical (penaltySample 0 dataPair) 1 ≤ empirical (penaltySample 0 dataPair) 0 ∧
    (1 : ℝ) ∉ (penaltyBall (E := ℝ) 0).carrier := by
  norm_num [penalty_mean,paired_mean,penalty_membership]

def high (x : ℝ) (_ : Fin 1) : ℝ := (x-4)^2
def shifted (x : ℝ) (_ : Fin 1) : ℝ := (x-4)^2-16

theorem missing_cap :
    (∀ x, 0 ≤ empirical high x) ∧ 1 < empirical high 0 ∧
    empirical (penaltySample 2 high) 2 ≤ empirical (penaltySample 2 high) 0 ∧
    (2 : ℝ) ∉ (penaltyBall (E := ℝ) 2).carrier := by
  refine ⟨fun x => ?_,?_,?_,two_outside⟩
  · simpa [empirical,high] using sq_nonneg (x-4)
  · norm_num [empirical,high]
  · norm_num [penaltySample,empirical,high]

theorem missing_floor :
    empirical shifted 0 ≤ 1 ∧ empirical shifted 2 < 0 ∧
    empirical (penaltySample 2 shifted) 2 ≤ empirical (penaltySample 2 shifted) 0 ∧
    (2 : ℝ) ∉ (penaltyBall (E := ℝ) 2).carrier := by
  refine ⟨?_,?_,?_,two_outside⟩ <;> norm_num [penaltySample,empirical,shifted]

end Tests.OnlinePenaltyBallCanary
