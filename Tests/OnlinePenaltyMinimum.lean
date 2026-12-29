import BanditRLProof.OnlinePenaltyMinimum
import Tests.OnlinePenaltyMean
import Tests.OnlinePenaltyBall
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyMinimumCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltyMeanCanary Tests.OnlinePenaltyBallCanary

theorem pair_cont : Continuous (empirical dataPair) := by
  simp_rw [show empirical dataPair = fun x => (x-1)^2 from funext paired_mean]
  fun_prop

theorem pair_attains (μ : ℝ) (hm : 0 < μ) :
    ∃ v, ∀ u, empirical (penaltySample μ dataPair) v ≤ empirical (penaltySample μ dataPair) u :=
  penalty_exists μ hm dataPair pair_cont paired_nonnegative

theorem half_best (u : ℝ) :
    empirical (penaltySample 2 dataPair) (1/2) ≤ empirical (penaltySample 2 dataPair) u := by
  rw [paired_objective,paired_objective]
  nlinarith [sq_nonneg (u-1/2)]

theorem half_feasible : (1/2 : ℝ) ∈ (penaltyBall (E := ℝ) 2).carrier :=
  penalty_every_minimum 2 (by norm_num) dataPair paired_nonnegative paired_zero.le _ half_best

theorem half_value : empirical (penaltySample 2 dataPair) (1/2) = 1/2 := by
  norm_num [paired_objective]

theorem half_infimum : sInf (Set.range (empirical (penaltySample 2 dataPair))) = 1/2 := by
  obtain ⟨v,_,hv,h⟩ := penalty_minimum 2 (by norm_num) dataPair pair_cont paired_nonnegative
    paired_zero.le
  exact h.symm.trans ((le_antisymm (hv (1/2)) (half_best v)).trans half_value)

theorem outside_optimum_without_cap (x : ℝ) :
    empirical (penaltySample 2 high) 2 ≤ empirical (penaltySample 2 high) x := by
  norm_num [penaltySample,empirical,high,Real.norm_eq_abs,sq_abs]
  nlinarith [sq_nonneg (x-2)]

end Tests.OnlinePenaltyMinimumCanary
