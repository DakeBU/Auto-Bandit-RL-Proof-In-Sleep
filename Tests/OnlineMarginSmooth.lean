import BanditRLProof.OnlineMarginSmooth
import Tests.OnlineSmoothSelf
import Tests.OnlineSquareMargin
import Mathlib.Tactic

open Set Finset BanditRL.OnlineConvex BanditRL.OnlineLearning.GroupNorm
open BanditRL.OnlineAdaptiveOSD
noncomputable section
namespace Tests.OnlineMarginSmoothCanary

open BanditRL.OnlineSmallLoss Tests.OnlineSmoothSelfCanary Tests.OnlineSquareMarginCanary

theorem unit_smooth :
    smoothRelative (fun x : ℝ => ‖x‖) (squareMargin 1) univ 2 := by
  simpa using square_margin_smooth (1 : ℝ) 1 (by simp)

theorem sharp_modulus (s : ℝ)
    (hs : smoothRelative (fun x : ℝ => ‖x‖) (squareMargin 1) univ s) :
    2 ≤ s := by
  have h := ((BanditRLProof.PolicyGradient.smooth_equiv hs.1).mpr hs).2 0 1
  rw [(square_margin_gradient _ _).gradient, unit_gradient.gradient] at h
  norm_num at h
  exact h

theorem zero_radius :
    SelfBoundedOn (fun x : ℝ => ‖x‖) (fun x => (squareMargin 0 x : EReal)) univ 0 := by
  simpa using square_margin_self (0 : ℝ) 0 (by simp) univ

theorem flat_cost (x : ℝ) : squareMargin 0 x = 1 := by
  simp [squareMargin, sourceHinge]

theorem empty_region :
    SelfBoundedOn (fun x : ℝ => ‖x‖) (fun x => (squareMargin 1 x : EReal)) ∅ 2 := by
  simpa using square_margin_self (1 : ℝ) 1 (by simp) ∅

end Tests.OnlineMarginSmoothCanary
