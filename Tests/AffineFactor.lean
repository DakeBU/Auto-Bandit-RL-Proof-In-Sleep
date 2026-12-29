import BanditRLProof.RL.AffineFactor
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.AffineFactorCanary

open BanditRLProof.PolicyGradient

theorem real_identity (b x : ℝ) : ‖iteratedFDeriv ℝ 1 (fun y : ℝ => b+y) x‖ = 1 := by
  simpa [ContinuousLinearMap.norm_id] using affine_iter_first (ContinuousLinearMap.id ℝ ℝ) b x

theorem real_second (b x : ℝ) : ‖iteratedFDeriv ℝ 2 (fun y : ℝ => b+y) x‖ = 0 :=
  affine_iter_higher (ContinuousLinearMap.id ℝ ℝ) b x 2 le_rfl

theorem real_large (x : ℝ) : ‖iteratedFDeriv ℝ 29 (fun y : ℝ => 3+y) x‖ = 0 :=
  affine_iter_higher (ContinuousLinearMap.id ℝ ℝ) 3 x 29 (by decide)

theorem real_negative (x : ℝ) : ‖iteratedFDeriv ℝ 1 (fun y : ℝ => 1-y) x‖ = 1 := by
  simpa [sub_eq_add_neg,ContinuousLinearMap.norm_id] using affine_iter_first (-(ContinuousLinearMap.id ℝ ℝ)) 1 x

theorem zero_factor (x : ℝ) : ‖iteratedFDeriv ℝ 1 (fun _ : ℝ => (4:ℝ)) x‖ = 0 := by
  simp

end Tests.AffineFactorCanary
