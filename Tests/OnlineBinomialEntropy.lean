import BanditRLProof.OnlineBinomialEntropy

open BanditRLProof.KLUCB
open BanditRL.OnlineBinomial

namespace Tests.OnlineBinomialEntropyCanary

theorem endpoint_without_trials :
    Real.exp (-(0:ℝ) * bernoulliKLCore 1 (1/2)) = 1 := by
  have h := entropy_top 0
  rw [Nat.cast_zero,pow_zero] at h
  exact h

theorem balanced_pair :
    (2:ℝ)^2 * Real.exp (-2 * bernoulliKLCore (1/2) (1/2)) = 4 := by
  have h := entropy_power 2 1 (by decide) (by decide)
  norm_num at h
  rw [h]
  norm_num

end Tests.OnlineBinomialEntropyCanary
