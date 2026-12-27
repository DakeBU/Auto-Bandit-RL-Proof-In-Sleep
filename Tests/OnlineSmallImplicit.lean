import BanditRLProof.OnlineSmallImplicit
import Tests.OnlineSmallRoot
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineSmallImplicitCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSmallRootCanary

theorem zero_comparator :
    (4:ℝ)-0 ≤ 4*1*1^2 + 2*1*Real.sqrt (1*0) := by
  apply implicit_regret <;> norm_num

theorem better_play :
    (1:ℝ)-4 ≤ 4*1*0^2 + 2*0*Real.sqrt (1*4) := by
  apply implicit_regret <;> norm_num

theorem zero_scale :
    (2:ℝ)-2 ≤ 4*0*3^2 + 2*3*Real.sqrt (0*2) := by
  apply implicit_regret <;> norm_num

theorem negative_scale_breaks :
    ¬ ((0:ℝ)-0 ≤ 4*(-1)*1^2 + 2*1*Real.sqrt ((-1)*0)) := by norm_num

end Tests.OnlineSmallImplicitCanary
