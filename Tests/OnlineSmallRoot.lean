import BanditRLProof.OnlineSmallRoot
import Tests.OnlineSelfBounded
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineSmallRootCanary

open BanditRL.OnlineSmallLoss

theorem root_sharp :
    (4:ℝ) ≤ 4/2 + 0 + Real.sqrt (4^2/4+0+4*0) := by
  apply root_barrier <;> norm_num

theorem additive_term :
    (5:ℝ) ≤ 0/2 + 2 + Real.sqrt (0^2/4+9+0*2) := by
  apply root_barrier <;> norm_num

theorem below_comparator :
    (7:ℝ) ≤ 0/2 + 10 + Real.sqrt (0^2/4+0+0*10) := by
  apply root_barrier <;> norm_num

theorem degenerate :
    (0:ℝ)/2 + 0 + Real.sqrt (0^2/4+0+0*0) ≤ 0 + 0 + Real.sqrt (0+0*0) :=
  root_relax 0 0 0 le_rfl le_rfl le_rfl

theorem both_terms :
    (3:ℝ)/2 + 4 + Real.sqrt (3^2/4+5+3*4) ≤ 3 + 4 + Real.sqrt (5+3*4) :=
  root_relax 3 5 4 (by norm_num) (by norm_num) (by norm_num)

end Tests.OnlineSmallRootCanary
