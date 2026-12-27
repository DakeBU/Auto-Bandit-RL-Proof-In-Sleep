import BanditRLProof.RL.BarrierCapTest
import Tests.PayingDiscount
import Tests.PayingProbe
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierCapTestCanary

open BanditRLProof.PolicyGradient Tests.PayingDiscountCanary Tests.PayingProbeCanary

theorem positive_discount : (1:ℝ)/1000 ∈ Set.Ioo 0 1 := by norm_num

theorem meaningful_accuracy : (20:ℝ)/999 ∈ Set.Ioo 0 (1/(1-1/1000)) := by norm_num

theorem actual_tuning : barrierWeight (1/1000) (20/999) 1 = 1/100 := by
  norm_num [barrierWeight]

theorem cap_strict : 8 * ((1:ℝ)/1000) / (1-1/1000)^3 + 2 * (1/100) < 3/100 := by
  norm_num

theorem infeasible_boundary : ¬ gradientSmooth (tableObjective penalizedValue) (3/100) := by
  intro h
  exact lt_irrefl _ (paying_smooth_floor loopKernel _ (by norm_num) h)

theorem infeasible_printed :
    ¬ ∃ β : ℝ, 0 < β ∧ gradientSmooth (tableObjective penalizedValue) β ∧
        β ≤ 8 * (1/1000) / (1-1/1000)^3 + 2 * (1/100) := by
  obtain ⟨σ,hσ,_,hm,hk,h⟩ := paying_cap_failure loopKernel
  rw [hk] at h
  simp only [Fintype.card_unit,Nat.cast_one,div_one] at h
  exact h

end Tests.BarrierCapTestCanary
