import BanditRLProof.RL.ZeroAscent
import Tests.TableGradient
import Tests.GradientTrajectory
import Tests.PayingRow
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.ZeroAscentCanary

open BanditRLProof.PolicyGradient Tests.TableGradientCanary Tests.GradientTrajectoryCanary Tests.PayingRowCanary

def zeroLogits : Unit → Bool → ℝ := 0

theorem gain_at_zero :
    letI := softmax_table_markov zeroLogits
    advantage loop payingReward (1/2) (softmaxTable zeroLogits) ((),true) = 1/2 := by
  letI := softmax_table_markov zeroLogits
  have h := stationary_consistency loop (softmaxTable zeroLogits) paying_range
    (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
  rw [advantage,h.2]
  simp only [loop,Kernel.deterministic_apply,integral_dirac]
  change payingReward ((),true) + 1/2 * stateValue loop (softmaxTable zeroLogits) payingReward (1/2) () -
    stateValue loop (softmaxTable zeroLogits) payingReward (1/2) () = 1/2
  rw [show stateValue loop (softmaxTable zeroLogits) payingReward (1/2) () = 1 from uniform_paying_value loop]
  norm_num [payingReward]

theorem climbs (η : ℝ) (he : 0 < η) :
    0 < gradientTrajectory (logitReturn loop (Measure.dirac ()) (1/2) payingReward) η zeroLogits 1 () true := by
  letI := softmax_table_markov zeroLogits
  have h := gradient_trajectory_entry loop (Measure.dirac ()) (1/2) (by norm_num) (by norm_num)
    payingReward paying_range η zeroLogits 0 () true
  dsimp only [gradientTrajectory] at h ⊢
  rw [h,gain_at_zero,show zeroLogits () true = 0 from rfl,zero_add]
  have hv := visit_positive loop (softmaxTable zeroLogits) (Measure.dirac ()) (1/2)
    (by norm_num) (by norm_num) () only_start
  have hp := softmaxProbability_pos (zeroLogits ()) true
  positivity

theorem stops (n : ℕ) :
    gradientTrajectory (logitReturn loop (Measure.dirac ()) (1/2) payingReward) 0 zeroLogits n () true = 0 := by
  rw [zero_trajectory]; rfl

theorem ceiling : (1-(1/2:ℝ))^3/8 = 1/64 := by norm_num

theorem strict_gap :
    letI := softmax_table_markov zeroLogits
    stateValue loop (softmaxTable zeroLogits) payingReward (1/2) () <
      topV loop payingReward (1/2) () := by
  letI := softmax_table_markov zeroLogits
  have h : stateValue loop (softmaxTable zeroLogits) payingReward (1/2) () = 1 :=
    uniform_paying_value loop
  rw [h]
  exact lt_of_lt_of_le (by norm_num) (better_paying_action loop)

end Tests.ZeroAscentCanary
