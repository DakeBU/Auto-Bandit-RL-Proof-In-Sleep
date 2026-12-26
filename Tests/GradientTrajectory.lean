import BanditRLProof.RL.GradientTrajectory
import Tests.TableGradient
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.GradientTrajectoryCanary

open BanditRLProof.PolicyGradient Tests.TableGradientCanary

theorem add_exact (η : ℝ) :
    gradientTrajectory readEntry η 0 1 () true = η := by
  simp [gradientTrajectory,selected]

theorem add_other (η : ℝ) :
    gradientTrajectory readEntry η 0 1 () false = 0 := by
  simp [gradientTrajectory,distinct]

theorem at_zero (θ : Unit → Bool → ℝ) (n : ℕ) :
    gradientTrajectory readEntry 0 θ n () true = θ () true := by
  rw [zero_trajectory]

theorem negative_step :
    gradientTrajectory readEntry (-2) 0 1 () true < 0 := by
  rw [add_exact]
  norm_num

theorem constant_run (η : ℝ) (n : ℕ) :
    gradientTrajectory (fun _ => 3) η (0 : Bool → Bool → ℝ) n = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext s a
    simp [gradientTrajectory,ih,constant_entry]

end Tests.GradientTrajectoryCanary
