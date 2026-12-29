import BanditRLProof.OnlineBoxProjection
import Tests.OnlineBoxPath
import Tests.OnlineBoxResponse
import Mathlib.Tactic

open Set Finset BanditRL BanditRL.OnlineConvex BanditRL.OnlineSubgradientPolicy
open scoped InnerProductSpace
noncomputable section
namespace Tests.OnlineBoxProjectionCanary

open BanditRL.OnlineAdaGrad Tests.OnlineBoxPathCanary Tests.OnlineBoxResponseCanary

theorem clip_left :
    OnlineGradientDescent.project (axisDomain (-2) 3 (by norm_num)) (-7) = -2 := by
  rw [axis_projection]
  norm_num

theorem clip_inside :
    OnlineGradientDescent.project (axisDomain (-2) 3 (by norm_num)) 2 = 2 := by
  rw [axis_projection]
  norm_num

theorem clip_right :
    OnlineGradientDescent.project (axisDomain (-2) 3 (by norm_num)) 6 = 3 := by
  rw [axis_projection]
  norm_num

theorem singleton_clip (v : ℝ) : OnlineGradientDescent.project (axisDomain 7 7 le_rfl) v = 7 := by
  rw [axis_projection,max_eq_right (min_le_right _ _)]

theorem inclusive_energy :
    OnlineAdaptiveOSD.energy (axisDomain 0 1 zero_le_one) (Real.sqrt 2 / 2) (1-0)
      (fun j z => ((signal 2 j () * z : ℝ) : EReal)) (1/2) (fun j _ _ _ => signal 2 j ()) 2 = 5 := by
  rw [axis_energy 0 1 zero_le_one (fun j => signal 2 j ())]
  norm_num [Finset.sum_range_succ,signal,level]

end Tests.OnlineBoxProjectionCanary
