import BanditRLProof.RL.GrowingRegularizer

open Filter BanditRLProof.RL.StageConfidence
open BanditRLProof.RL.UniformLoss

namespace Tests.GrowingRegularizerCanary

theorem surpass_constant (C : ℝ) (hC : 0 < C) :
    ∀ᶠ K : ℕ in atTop, C < radius 1 K K 1 (1/2) 1 := by
  filter_upwards [growing_regularizer 0 C hC] with K h
  simpa using h 1 le_rfl

theorem surpass_square_log :
    ∀ᶠ K : ℕ in atTop, 10 * Real.log K ^ 2 < radius 1 K K 1 (1/2) 3 := by
  filter_upwards [growing_regularizer 2 10 (by norm_num)] with K h
  exact h 3 (by norm_num)

end Tests.GrowingRegularizerCanary
