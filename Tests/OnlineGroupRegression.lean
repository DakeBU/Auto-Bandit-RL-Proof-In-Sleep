import BanditRLProof.OnlineGroupRegression
open Finset
open scoped InnerProductSpace
noncomputable section
open BanditRL.OnlineLearning.GroupNorm
namespace Tests.OnlineGroupRegressionCanary

theorem fit_free (k : ℕ) : |paired (oneFeature k) exactFit - 8| = 0 := by
  rw [first_pair]
  norm_num [exactFit]

theorem no_move (q α : ℝ) (Z : ℕ → Fin 2 → ℝ) :
    groupScore q α Z (fun _ => 0) 1 = 0 := by
  simp [groupScore,groupPlay,paired,lossSlope]

theorem last_prediction :
    paired (oneFeature 255) (groupPlay 2 (2 * Real.sqrt 2) 255
      (groupScore 2 (2 * Real.sqrt 2) oneFeature (fun _ => 8) 255)) =
    255 / (2 * Real.sqrt 2 * 16) := by
  rw [(regression_path 255 (by decide)).2]
  norm_num
  rw [show (256:ℝ) = 16^2 by norm_num,Real.sqrt_sq (by norm_num)]

end Tests.OnlineGroupRegressionCanary
