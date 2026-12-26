import BanditRLProof.OnlinePenaltyBound
import Tests.OnlinePenaltySupport
import Tests.OnlinePenaltyCurvature
import Tests.OnlinePenaltyImage
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyBoundCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltySupportCanary Tests.OnlinePenaltyCurvatureCanary Tests.OnlinePenaltyImageCanary

theorem original_cap (x b : ℝ)
    (hb : b ∈ SourceSubdifferential (fun z => (bend z : EReal)) x) : ‖b‖ ≤ 1 :=
  all_supports_bounded bend 1 bend_support x b hb

theorem kink_cap (g : ℝ) (hg : g ∈ SourceSubdifferential tilted 1) : ‖g‖ ≤ 3 := by
  rw [as_tilted] at hg
  convert penalty_bound 2 (by norm_num) bend bend_convex 1 1 1 (by norm_num)
    (original_cap 1) g hg using 1
  norm_num

theorem ball_cap (x : ℝ) (hx : ‖x‖ ≤ 1) (g : ℝ) (hg : g ∈ SourceSubdifferential tilted x) :
    ‖g‖ ≤ 3 := by
  rw [as_tilted] at hg
  have h := penalty_radius_bound 2 (by norm_num) bend bend_data 1 original_cap x
    (by simpa using hx) g hg
  norm_num at h
  exact h

theorem sharp : ∃ g ∈ SourceSubdifferential tilted 1, ‖g‖ = 3 :=
  ⟨3,at_kink_high,by norm_num⟩

theorem too_small : ¬∀ g ∈ SourceSubdifferential tilted 1, ‖g‖ ≤ 2 := by
  intro h
  have t := h 3 at_kink_high
  norm_num at t

end Tests.OnlinePenaltyBoundCanary
