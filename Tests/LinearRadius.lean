import BanditRLProof.RL.LinearRadius

open BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.LinearRadiusCanary

theorem empty_data_excluded (m : ℕ) (h : linearBatch 0 0 0 1 (1/2) ≤ m) :
    0 < m ∧ 2 / (m:ℝ) ≤ 1 := by
  simpa [qRadius] using linear_radius 0 0 m 0 1 (1/2) le_rfl zero_lt_one
    (by norm_num) (by norm_num) h

theorem approximation_ceiling (H d : ℕ) (W p : ℝ) : 8 ≤ linearBatch H d W (1/2) p := by
  refine le_trans ?_ (le_max_left _ _)
  norm_num

end Tests.LinearRadiusCanary
