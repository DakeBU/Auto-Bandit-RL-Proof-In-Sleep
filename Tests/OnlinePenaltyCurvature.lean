import BanditRLProof.OnlinePenaltyCurvature
import Tests.OnlinePenaltySupport
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlinePenaltyCurvatureCanary

open BanditRL.OnlineTraining Tests.OnlinePenaltySupportCanary

theorem bend_convex : ConvexOn ℝ Set.univ bend :=
  theorem_2_21 bend Set.univ convex_univ bend_data.2

theorem interval_modulus : curvature tilted (Set.Icc 0 1) 2 := by
  rw [as_tilted]
  exact penalty_curvature 2 bend bend_data _ (convex_Icc 0 1)

theorem full_modulus : curvature tilted Set.univ 2 := by
  rw [as_tilted]
  exact penalty_chord 2 bend bend_convex _ convex_univ

theorem affine_modulus (μ : ℝ) :
    curvature (fun z : ℝ => ((μ/2*‖z‖^2 + z : ℝ) : EReal)) Set.univ μ :=
  penalty_chord μ (fun x : ℝ => x) (convexOn_id convex_univ) _ convex_univ

end Tests.OnlinePenaltyCurvatureCanary
