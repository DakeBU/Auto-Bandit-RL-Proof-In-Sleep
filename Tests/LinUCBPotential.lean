import BanditRLProof.RL.LinUCBPotential

open MeasureTheory Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB

namespace Tests.LinUCBPotentialCanary

theorem first_double (x : ℕ → Fin 1 → ℝ) (h : x 0 0 = 1) :
    (regularizedPrefixFeatureGram 1 x 1).det = 2 := by
  rw [growth 1 x 1 zero_lt_one,det_regularizedPrefixFeatureGram_zero]
  norm_num [width_square 1 x 0 zero_lt_one, regularizedPrefixFeatureGram_zero, dotProduct, h]

theorem zero_length (x : ℕ → Fin 3 → ℝ) :
    (∑ t ∈ Finset.range 0, min ((widthAt 1 x t)^2) 1) ≤ 2 * logCost 3 0 1 1 :=
  (potential 1 1 x 0 (by decide) zero_lt_one (by simp)).2.2

theorem negative_bound (x : ℕ → Fin 1 → ℝ) (h : ∀ t, x t 0 = 1) :
    (∑ t ∈ Finset.range 3, min ((widthAt 1 x t)^2) 1) ≤ 2 * Real.log 4 := by
  have hh := (potential 1 (-1) x 3 zero_lt_one zero_lt_one
    (by intro t _; simp [dotProduct,h])).2.2
  norm_num [logCost] at hh
  exact hh

end Tests.LinUCBPotentialCanary
