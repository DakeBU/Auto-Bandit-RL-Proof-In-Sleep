import BanditRLProof.RL.RadiusGrowth

open Filter BanditRLProof.RL.StageConfidence
open BanditRLProof.RL.UniformLoss

namespace Tests.RadiusGrowthCanary

theorem unit_model (K : ℕ) (hk : 2 ≤ K) :
    radius 1 K 1 1 (1/2) 1 ≤ Real.sqrt (34 * Real.log K) + 3 := by
  have ht : (2:ℝ) ≤ K := by exact_mod_cast hk
  have h := radius_growth 1 K 0 1 1 (1/2) 1 1 1 K one_pos hk le_rfl le_rfl
    (by norm_num) (by norm_num) le_rfl one_pos one_pos ht (by exact_mod_cast (show 1 ≤ K by omega)) le_rfl
    (by linarith) (by simp) (by simp) (by
      rw [Real.log_one]
      refine add_nonneg (add_nonneg (mul_nonneg (by norm_num) ?_) ?_)
        (mul_nonneg (by norm_num) ?_) <;>
        exact Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  norm_num at h ⊢
  linarith

theorem coefficient_six (R : ℝ) (hR : 2 ≤ R) :
    Real.log (1 + 6 * (1:ℝ)) ≤ 3 * Real.log R := by
  have h := envelope_log R 6 1 0 3 (by linarith) (by norm_num)
    ((show (1:ℝ)+6 ≤ 2^3 by norm_num).trans (pow_le_pow_left₀ (by norm_num) hR _))
    zero_le_one (by simp)
  simpa using h

end Tests.RadiusGrowthCanary
