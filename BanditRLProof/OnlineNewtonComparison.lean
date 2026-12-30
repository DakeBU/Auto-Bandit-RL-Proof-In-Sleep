import BanditRLProof.OnlineONSMatrix
import BanditRLProof.OnlineConvexExtended
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 123–124, Remark 7.30, Definition 7.31 and Propositions 7.32–7.34.
Compare the online Newton increment with the actual second derivative for a square loss.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem ons_square_slope (x : ℝ) : deriv (fun u : ℝ => u^2) x = 2*x := by
  simp

theorem ons_square_model (x y : ℝ) (hx : x ∈ Icc (-1) 1) :
    x^2 - y^2 ≤ deriv (fun u : ℝ => u^2) x * (x-y) -
      (1/2:ℝ)/2 * (deriv (fun u : ℝ => u^2) x * (x-y))^2 := by
  rw [ons_square_slope]
  have h : 0 ≤ (1-x^2)*(x-y)^2 := by
    apply mul_nonneg _ (sq_nonneg _)
    nlinarith [mul_nonneg (sub_nonneg.mpr hx.2) (sub_nonneg.mpr hx.1)]
  linarith

theorem ons_square_curvature : deriv (deriv (fun u : ℝ => u^2)) 0 = 2 := by
  rw [show deriv (fun u : ℝ => u^2) = fun x => 2*x from funext ons_square_slope]
  simpa using ((hasDerivAt_id' (0 : ℝ)).const_mul 2).deriv

theorem ons_increment_ne_hessian :
    let g : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => deriv (fun u : ℝ => u^2) 0)
    onsIncrement (1/2) g 0 0 = 0 ∧
    onsIncrement (1/2) g 0 0 ≠ deriv (deriv (fun u : ℝ => u^2)) 0 := by
  dsimp only
  rw [ons_square_curvature]
  simp [onsIncrement, Matrix.smul_apply, rankOneGram]

end BanditRL.OnlineLearning.ExpConcavity
