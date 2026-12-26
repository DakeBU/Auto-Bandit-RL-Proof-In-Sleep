import BanditRLProof.OnlinePenaltyImage
import Tests.OnlinePenaltySupport
import Tests.OnlinePenaltyCurvature
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyImageCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltySupportCanary Tests.OnlinePenaltyCurvatureCanary

theorem both_slopes : (SourceSubdifferential tilted 1).Nontrivial :=
  ⟨1,at_kink_low,3,at_kink_high,by norm_num⟩

theorem pulled_low :
    (1 - (2:ℝ) • (1:ℝ)) ∈ SourceSubdifferential (fun z => (bend z : EReal)) 1 :=
  penalty_pull 2 (by norm_num) bend bend_convex 1 1 (by rw [← as_tilted]; exact at_kink_low)

theorem exact_set : SourceSubdifferential tilted 1 =
    (fun b : ℝ => (2:ℝ) • (1:ℝ) + b) '' SourceSubdifferential (fun z => (bend z : EReal)) 1 := by
  rw [as_tilted]
  exact penalty_image 2 (by norm_num) bend bend_convex 1

end Tests.OnlinePenaltyImageCanary
