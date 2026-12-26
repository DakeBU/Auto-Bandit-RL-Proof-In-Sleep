import BanditRLProof.RL.StochasticAscent
import Tests.SmoothMoments
import Tests.StochasticGain
import Tests.StochasticBudget
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace Tests.StochasticAscentCanary

open BanditRLProof.PolicyGradient Tests.SmoothMomentsCanary Tests.StochasticGainCanary Tests.StochasticBudgetCanary

open BanditRLProof.DiscountedRL

theorem zero_cap (x : ℝ) : bowl x ≤ 0 := neg_nonpos.mpr (sq_nonneg _)

theorem single_average :
    1 / ((1:ℕ):ℝ) * (∑ t ∈ range 1, ∫ b, ‖gradient bowl (positions t b)‖^2 ∂fairBit) ≤ 2 := by
  have h := lemma_9_9 fairBit (by norm_num) bowl_smooth (by norm_num : (0:ℝ) < 1/2)
    le_rfl _ _ _ 1 single_run (by decide) 0 zero_cap
  refine h.trans_eq ?_
  norm_num [bowl]

theorem single_minimum :
    (range 1).inf' (nonempty_range_iff.mpr (by decide))
      (fun t => ∫ b, ‖gradient bowl (positions t b)‖^2 ∂fairBit) ≤ 2 := by
  have h := least_expected_gradient fairBit (by norm_num) bowl_smooth (by norm_num : (0:ℝ) < 1/2)
    le_rfl _ _ _ 1 single_run (by decide) 0 zero_cap
  refine h.trans_eq ?_
  norm_num [bowl]

theorem constant_run (T : ℕ) :
    stochasticPrefix fairBit (fun _ : ℝ => (7:ℝ)) 0 (fun _ _ => 0) (fun _ _ => 0) 1 0 T := by
  refine ⟨EventuallyEq.rfl,fun _ _ => measurable_const,fun _ _ => ⟨measurable_const,?_,?_,?_⟩⟩
  · simp
  · simp [MeasurableSpace.comap_const]
  · unfold noiseBound
    simp [MeasurableSpace.comap_const,condLExp_const bot_le]
    exact EventuallyLE.rfl

theorem noiseless (T : ℕ) (ht : 0 < T) :
    1 / (T:ℝ) * (∑ _t ∈ range T, ∫ _b : Bool,
      ‖gradient (fun _ : ℝ => (7:ℝ)) 0‖^2 ∂fairBit) ≤ 0 := by
  have hs : gradientSmooth (fun _ : ℝ => (7:ℝ)) 1 :=
    ⟨differentiable_const _,fun _ _ => by simp⟩
  have h := lemma_9_9 fairBit zero_lt_one hs zero_lt_one (by norm_num)
    _ _ _ T (constant_run T) ht 7 (fun _ => le_rfl)
  refine h.trans_eq ?_
  simp

theorem different_order :
    (∫ b, min (toss b) (2 - toss b) ∂fairBit) <
      min (∫ b, toss b ∂fairBit) (∫ b, 2 - toss b ∂fairBit) := by
  rw [integral_fintype Integrable.of_finite,integral_fintype Integrable.of_finite,
    integral_fintype Integrable.of_finite]
  norm_num [fair_mass,toss,Fintype.sum_bool]

end Tests.StochasticAscentCanary
