import BanditRLProof.RL.QueryLowerBound
open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL.Query
noncomputable section
namespace Tests.QueryCanary

theorem too_short (alg : BanditRLProof.Thompson.HistoryAlgorithm (Arm 1 1) (Fin 2))
    (report : Kernel (Trace 1 1 22) (Pair 1 1 → ℝ)) [IsMarkovKernel report] :
    ¬ accurate (1/2) (1/128) (1/32768) alg report := by
  intro ha
  have h := query_lower 1 1 22 (by decide) (by decide) _ _ _ le_rfl (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) alg report ha
  have l := Real.log_le_sub_one_of_pos (show 0 < (4:ℝ)⁻¹ by norm_num)
  rw [Real.log_inv] at l
  norm_num at h l
  linarith

end Tests.QueryCanary
