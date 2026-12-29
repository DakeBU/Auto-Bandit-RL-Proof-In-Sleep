import BanditRLProof.OnlineBinomialPoint

open BanditRLProof.KLUCB
open BanditRL.OnlineBinomial

namespace Tests.OnlineBinomialPointCanary

theorem two_trials :
    (1/3:ℝ) * Real.exp (-2 * bernoulliKLCore (1/2) (1/2)) * Real.sqrt 2 < 1/2 := by
  have h := (coefficient_lower 2 1 (by decide) (by decide)).2
  norm_num [Nat.choose] at h
  rw [neg_mul]
  exact h

theorem last_interior (n : ℕ) (hn : 2 ≤ n) :
    let k := n-1
    let z := Real.exp (-(n:ℝ)*bernoulliKLCore ((k:ℝ)/n) (1/2))
    (1/3:ℝ) * z * Real.sqrt ((n:ℝ)/((k:ℝ)*((n:ℝ)-k))) <
      (1/2:ℝ)^n * (n.choose k:ℝ) := by
  exact (coefficient_lower n (n-1) (by omega) (by omega)).2

end Tests.OnlineBinomialPointCanary
