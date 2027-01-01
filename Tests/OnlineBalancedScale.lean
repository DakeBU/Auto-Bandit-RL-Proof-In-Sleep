import BanditRLProof.OnlineBalancedScale
open Finset
open scoped InnerProductSpace
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineBalancedScaleCanary

theorem two_scale (L : ℝ) (h : 0 < L) : balancedScale 2 L = L * 2 := by
  rw [(balanced_identity 2 L (by decide) h).2.1]
  unfold groupCoefficient
  push_cast
  rw [log_factor]

theorem three_exponent : groupExponent 3 = 2 * Real.log 3 := by
  unfold groupExponent
  push_cast
  have h := exponent_large (n := 3) (by decide)
  push_cast at h
  exact max_eq_left (by linarith)

theorem zero_round (R : ℝ) (h : R ≤ 0) : R ≤ groupCoefficient 2 * Real.sqrt 0 := by
  simpa using h

end Tests.OnlineBalancedScaleCanary
