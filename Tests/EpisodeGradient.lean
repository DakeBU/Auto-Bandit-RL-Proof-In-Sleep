import BanditRLProof.RL.EpisodeGradient
import Tests.EpisodePrefix
import Tests.EpisodeRemainder
import Tests.EpisodeIntegrability
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.EpisodeGradientCanary

open BanditRLProof.PolicyGradient Tests.EpisodePrefixCanary Tests.EpisodeRemainderCanary Tests.EpisodeIntegrabilityCanary

def fixedActor (_ : ℝ) : Kernel Unit Unit := Kernel.id

instance fixed_actor_markov (u) : IsMarkovKernel (fixedActor u) := by unfold fixedActor; infer_instance

def sameState : Kernel (Unit × Unit) Unit := Kernel.const _ (Measure.dirac ())

instance same_state_markov : IsMarkovKernel sameState := by unfold sameState; infer_instance

def trivialReward (_ : Unit × Unit) : ℝ := 1

theorem one_reward (x) : trivialReward x ∈ Set.Icc (0:ℝ) 1 := by simp [trivialReward]

theorem fixed_diff (x : Unit × Unit) :
    DifferentiableAt ℝ (fun u => (fixedActor u x.1).real {x.2}) 0 := by
  unfold fixedActor
  exact differentiableAt_const _

theorem fixed_zero (x : Unit × Unit) :
    scoreVector fixedActor 0 x = 0 := by
  simp [scoreVector,supportedScore,fixedActor]

def actorPaths : Measure (ℕ → Unit × Unit) :=
  paths (transition sameState (fixedActor 0)) (choose (fixedActor 0) ∘ₘ Measure.dirac ())

def fixedObjective (u : ℝ) : ℝ :=
  expected (transition sameState (fixedActor u)) (choose (fixedActor u) ∘ₘ Measure.dirac ())
    trivialReward (1/2)

theorem bias_at_zero_weight (T : ℕ) :
    gradient fixedObjective 0 =
      ∫ ω, episodeVector trivialReward (1/2) (scoreVector fixedActor 0) T ω ∂actorPaths := by
  have h := episode_bias sameState (Measure.dirac ()) (1/2) (by norm_num) (by norm_num)
    trivialReward one_reward fixedActor 0 fixed_diff 0 le_rfl (fun x => by simp [fixed_zero]) T
  simpa only [mul_zero,zero_div,zero_add,norm_le_zero_iff,sub_eq_zero] using h

theorem gradient_convergence :
    Tendsto (fun T : ℕ =>
      ∫ ω, episodeVector trivialReward (1/2) (scoreVector fixedActor 0) T ω ∂actorPaths)
      atTop (𝓝 (gradient fixedObjective 0)) :=
  episode_gradient_limit sameState (Measure.dirac ()) (1/2) (by norm_num) (by norm_num)
    trivialReward one_reward fixedActor 0 fixed_diff

end Tests.EpisodeGradientCanary
