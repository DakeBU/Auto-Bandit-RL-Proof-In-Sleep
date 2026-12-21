import BanditRLProof.RL.PrefixConfidence
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Agarwal et al., June 27, 2026. Corollary A.17, p. 196. If the regularizer equals the budget, the given radius
exceeds every fixed polylogarithmic allowance eventually. This concerns the radius only.
-/

open Filter BanditRLProof.RL.StageConfidence

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem growing_regularizer :
  ∀ (q : ℕ) (C : ℝ), 0 < C →
    ∀ᶠ K : ℕ in atTop, ∀ N : ℝ, 1 ≤ N →
      C * Real.log K ^ q < radius 1 K K 1 (1/2) N := by
  intro q C hC
  have ht := (isLittleO_log_rpow_rpow_atTop (q:ℝ) (by norm_num : (0:ℝ) < 1/2)).def
    (show 0 < 1/C by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually ht] with K hk
  intro N _
  change ‖Real.log (K:ℝ) ^ (q : ℝ)‖ ≤ 1/C * ‖(K:ℝ) ^ ((1:ℝ)/2)‖ at hk
  rw [Real.rpow_natCast,← Real.sqrt_eq_rpow,Real.norm_eq_abs,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),one_div,← div_eq_inv_mul] at hk
  have hb := (le_div_iff₀ hC).mp ((le_abs_self _).trans hk)
  unfold radius
  rw [Nat.cast_one,Real.sqrt_one,mul_one,mul_one]
  linarith only [hb,show 0 ≤ 1 * Real.sqrt ((1:ℝ) * Real.log (1 + (K:ℝ)/K) +
    2 * Real.log (N/(1/2))) by positivity]

end BanditRLProof.RL.UniformLoss
