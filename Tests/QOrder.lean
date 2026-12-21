import BanditRLProof.RL.QOrder

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.QOrderCanary

theorem half_at_boundary (m : ℕ) (hm : 0 < m) :
    qRadius 0 m 0 1 (1/2) ≤ 15 * qScale 0 m 0 1 (1/2) :=
  q_rate _ _ _ _ _ hm le_rfl le_rfl (by norm_num) le_rfl

theorem log_allowance : 1/2 ≤ Real.log 2 := by
  simpa using (log_budget 0 (1/2) le_rfl (by norm_num) le_rfl).2.1

end Tests.QOrderCanary
