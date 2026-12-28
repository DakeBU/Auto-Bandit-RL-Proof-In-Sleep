import BanditRLProof.OnlineRateRoots

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Express the real bracket as a scaled objective with the two additive terms intact.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem bracket_objective (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) (U L ε : ℝ) :
    lowerBracket T U L ε A =
      4*ε * penaltyObjective (Real.sqrt T*U*L/(4*ε)) (Real.sqrt (2*A-1)) - 2*U*L + ε := by
  have he : (Real.sqrt (2*A-1))^2/2 = A-1/2 := by
    rw [Real.sq_sqrt (by linarith)]
    ring
  unfold lowerBracket penaltyObjective
  rw [(target_ratio T A ha hu).2,target_exponent T A ha hu,he]

end BanditRL.OnlineLower
