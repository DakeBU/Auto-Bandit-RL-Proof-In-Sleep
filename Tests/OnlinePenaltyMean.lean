import BanditRLProof.OnlinePenaltyMean
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyMeanCanary

open BanditRL.OnlineTraining

def dataPair (x : ℝ) (i : Fin 2) : ℝ := if i = 0 then 0 else 2*(x-1)^2

theorem paired_mean (x : ℝ) : empirical dataPair x = (x-1)^2 := by
  norm_num [empirical,dataPair,Fin.sum_univ_two]

theorem paired_nonnegative (x : ℝ) : 0 ≤ empirical dataPair x := by
  rw [paired_mean]
  positivity

theorem paired_zero : empirical dataPair 0 = 1 := by norm_num [paired_mean]

theorem paired_objective (x : ℝ) :
    empirical (penaltySample 2 dataPair) x = x^2 + (x-1)^2 := by
  rw [penalty_mean,paired_mean,Real.norm_eq_abs,sq_abs]
  norm_num

theorem paired_start : empirical (penaltySample 2 dataPair) 0 = 1 :=
  (penalty_origin 2 dataPair).trans paired_zero

theorem lower_any (μ : ℝ) (hm : 0 < μ) (x : ℝ) :
    μ/2 * ‖x‖^2 ≤ empirical (penaltySample μ dataPair) x :=
  penalty_floor μ hm dataPair paired_nonnegative x

theorem penalty_once : empirical (penaltySample 2 dataPair) 1 = 1 := by
  norm_num [paired_objective]

end Tests.OnlinePenaltyMeanCanary
