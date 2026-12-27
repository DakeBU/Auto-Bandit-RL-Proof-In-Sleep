import BanditRLProof.RL.LockedDirection
import Tests.LockedValue
import Tests.LockedVisitation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.LockedDirectionCanary

open BanditRLProof.PolicyGradient Tests.LockedValueCanary Tests.LockedVisitationCanary

abbrev post (L : Param →ₗ[ℝ] Param) := preconditionedTableStep localV L (Real.log 2) flat

theorem zero_at_nonuniform :
    gradient (tableObjective localV) (tableVector (fun _ a => if a then 7 else 2)) = 0 :=
  locked_zero_gradient stay stay_apply _

theorem zero_linear : post 0 = flat := locked_no_update stay stay_apply _ _ _

theorem identity_linear : post LinearMap.id = flat := locked_no_update stay stay_apply _ _ _

theorem nonzero_linear_map : (LinearMap.id : Param →ₗ[ℝ] Param) ≠ 0 := by
  intro h
  have he := congrArg (fun f : Param →ₗ[ℝ] Param => (f (tableVector (fun _ _ => 1))) (true,true)) h
  norm_num [tableVector] at he

theorem no_common_shift (L : Param →ₗ[ℝ] Param) :
    ¬ ∃ v : Bool → ℝ, ∀ s a, post L s a =
      Real.log 2 / (1-1/2) * lockedAdv stay s a + Real.log 2 * v s :=
  locked_no_offset stay stay_apply L

end Tests.LockedDirectionCanary
