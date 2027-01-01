import BanditRLProof.RL.SoftmaxConvergence
import Tests.AscentScale
import Tests.AscentProgress
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.SoftmaxConvergenceCanary

open BanditRLProof.PolicyGradient Tests.AscentScaleCanary Tests.AscentProgressCanary

abbrev oneState : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)

def atCeiling (t : ℕ) :=
  softmaxTable (gradientTrajectory (logitReturn oneState (Measure.dirac ()) (1/2) payingReward)
    (1/64) 0 t)

instance ceiling_markov (t : ℕ) : IsMarkovKernel (atCeiling t) := softmax_table_markov _

theorem singleton_full : ∀ s : Unit, 0 < (Measure.dirac ()).real {s} := by
  intro s
  cases s
  rw [show ({()} : Set Unit) = Set.univ by ext x; cases x; simp,probReal_univ]
  exact zero_lt_one

theorem on_boundary : (1/64:ℝ) ∈ Set.Ioc 0 ((1-1/2)^3/8) := by norm_num

theorem reaches_optimum :
    Tendsto (fun t => stateValue oneState (atCeiling t) payingReward (1/2) ()) atTop
      (𝓝 (topV oneState payingReward (1/2) ())) :=
  theorem_10_3 oneState (Measure.dirac ()) (1/2) (by norm_num) (by norm_num)
    payingReward paying_range (1/64) on_boundary 0 singleton_full ()

theorem optimum_two : topV oneState payingReward (1/2) () = 2 := by
  apply le_antisymm _ (better_paying_action oneState)
  apply le_of_tendsto reaches_optimum
  apply Eventually.of_forall
  intro t
  have h := (state_interval oneState (atCeiling t) (1/2) (by norm_num) (by norm_num)
    payingReward paying_range ()).2
  norm_num at h
  exact h

theorem numerical_limit :
    Tendsto (fun t => stateValue oneState (atCeiling t) payingReward (1/2) ()) atTop (𝓝 2) := by
  simpa only [optimum_two] using reaches_optimum

theorem distinct_start : stateValue oneState (atCeiling 0) payingReward (1/2) () ≠
    topV oneState payingReward (1/2) () := by
  rw [optimum_two, show stateValue oneState (atCeiling 0) payingReward (1/2) () = 1 from
    uniform_paying_value oneState]
  norm_num

end Tests.SoftmaxConvergenceCanary
