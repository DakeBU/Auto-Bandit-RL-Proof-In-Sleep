import BanditRLProof.OnlineKinkTranslation
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
noncomputable section
namespace Tests.OnlineKinkTranslationCanary

open BanditRL.OnlineSmallLoss

theorem translated_three :
    SourceSubdifferential (fun y : ℝ => ((|y-3| : ℝ) : EReal)) 3 = Icc (-1 : ℝ) 1 := by
  rw [abs_shift_support,sub_self,abs_subgradient_zero]

theorem left_support :
    SourceSubdifferential (fun z => (shiftedKink z : EReal)) 0 = {(-1 : ℝ)} := by
  rw [shifted_support]
  norm_num

theorem optimal_support :
    SourceSubdifferential (fun z => (shiftedKink z : EReal)) 1 = {(0 : ℝ)} := by
  rw [shifted_support]
  norm_num

theorem whole_interval :
    SourceSubdifferential (fun z => (shiftedKink z : EReal)) 2 = Icc (1 : ℝ) 3 := by
  rw [shifted_support]
  norm_num

theorem interior_support :
    (2:ℝ) ∈ SourceSubdifferential (fun z => (shiftedKink z : EReal)) 2 := by
  rw [whole_interval]
  norm_num

theorem right_support :
    SourceSubdifferential (fun z => (shiftedKink z : EReal)) 3 = {(4 : ℝ)} := by
  rw [shifted_support]
  norm_num

end Tests.OnlineKinkTranslationCanary
