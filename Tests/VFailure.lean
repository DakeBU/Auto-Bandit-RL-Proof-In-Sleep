import BanditRLProof.RL.VFailure

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.DiscountedRL
open BanditRLProof.RL.UniformLoss

namespace Tests.VFailureCanary

theorem radius_at_budget : vRadius 16384 < 1 :=
  v_small _ (by norm_num)

theorem failure_threshold :
    (1:ℝ≥0∞)/4 < ENNReal.ofReal (1-(1:ℝ)/2) := by
  rw [show 1-(1:ℝ)/2 = 1/2 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
  norm_num

end Tests.VFailureCanary
