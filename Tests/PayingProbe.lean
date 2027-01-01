import BanditRLProof.RL.PayingProbe
import Tests.PayingDiscount
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.PayingProbeCanary

open BanditRLProof.PolicyGradient Tests.PayingDiscountCanary

abbrev penalizedValue :=
  barrierObjective (logitReturn loopKernel atState (1/1000) payingReward) (1/100)

theorem inactive_probe : probeLogits () false = 0 := rfl

theorem finite_change : 0 < probeLogits () true := Real.log_pos (by norm_num)

theorem changed_return :
    logitReturn loopKernel atState (1/1000) payingReward probeLogits = 800/999 := by
  rw [paying_return_discount _ _ (by norm_num) (by norm_num),paying_probe_probabilities.2]
  norm_num

theorem initial_component :
    tableGradient penalizedValue 0 () true = 250/999 := by
  rw [paying_barrier_coordinate _ _ (by norm_num) (by norm_num)]
  simp only [paying_probe_probabilities.1]
  norm_num

theorem probe_component :
    tableGradient penalizedValue probeLogits () true = 157003/999000 := by
  rw [paying_barrier_coordinate _ _ (by norm_num) (by norm_num)]
  simp only [paying_probe_probabilities.2]
  norm_num

theorem exact_difference :
    tableGradient penalizedValue 0 () true -
      tableGradient penalizedValue probeLogits () true = 10333/111000 := by
  rw [initial_component,probe_component]
  norm_num

theorem reverse_component (β : ℝ) (h : gradientSmooth (tableObjective penalizedValue) β) :
    |tableGradient penalizedValue probeLogits () true - tableGradient penalizedValue 0 () true| ≤
      β * tableMagnitude (probeLogits - (0:Unit → Bool → ℝ)) :=
  smooth_table_coordinate _ _ h _ _ () true

end Tests.PayingProbeCanary
