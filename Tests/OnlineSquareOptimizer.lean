import BanditRLProof.OnlineSquareOptimizer

open scoped NNReal
open SignType
open BanditRL.OnlineConvex

namespace Tests.OnlineSquareOptimizerCanary

theorem negative_sign (a b θ : ℝ) (ha : 0 < a) (hb : 0 < b) (hθ : θ < 0) :
    let w : ℝ := lambertW (a*θ^2/b^2).toNNReal
    let q := -Real.sqrt a * Real.sqrt w
    ∀ x, x ≠ q → θ*x - b*Real.exp (x^2/(2*a)) < θ*q - b*Real.exp (q^2/(2*a)) := by
  simpa [sign_neg hθ] using (square_optimizer a b θ ha hb).1

theorem zero_unique (y : ℝ) (hy : y ≠ 0) : 1 < Real.exp (y^2/2) := by
  have h := square_standard 0 y (by simpa using hy)
  simpa using h

end Tests.OnlineSquareOptimizerCanary
