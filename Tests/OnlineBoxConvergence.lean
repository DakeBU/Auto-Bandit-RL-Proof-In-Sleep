import BanditRLProof.OnlineBoxConvergence
import Tests.OnlineBoxSample
import Tests.OnlineBoxEmpirical
import Tests.OnlineBoxSamplingRate
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Set Filter
open BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy BanditRL.OnlineTraining
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineBoxConvergenceCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxSampleCanary Tests.OnlineBoxEmpiricalCanary Tests.OnlineBoxSamplingRateCanary

theorem minimizing (z : Line) (hz : ∀ i, z i ∈ Icc (l i) (r i)) :
    empirical cost (pt (-1)) ≤ empirical cost z := by
  rw [mean_value,mean_value]
  exact div_le_div_of_nonneg_right (hz ()).1 (by norm_num)

theorem optimal_gap (T : ℕ) (h : 0 < T) :
    0 ≤ boxExpectedGap l r 0 cost T (pt (-1)) :=
  sample_box_min_nonneg l r 0 zero_allowed cost _ minimizing h

theorem feasible_negative : boxExpectedGap l r 0 cost 1 (pt 1) = -(1/4) := by
  rw [one_sample_gap]
  rfl

theorem positive_gap : boxExpectedGap l r 0 cost 1 (pt (-1)) = 1/4 := by
  rw [one_sample_gap]
  norm_num [pt]

theorem limit_at_left :
    Tendsto (fun T => boxExpectedGap l r 0 cost T (pt (-1))) atTop (nhds 0) :=
  sample_box_converges l r 0 zero_allowed cost supports cost_measurable convex_sample
    (fun _ => 1) (fun _ => zero_le_one) sample_caps _ (interval (-1) (by norm_num [Set.mem_Icc])) minimizing

end Tests.OnlineBoxConvergenceCanary
