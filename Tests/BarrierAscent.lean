import BanditRLProof.RL.BarrierAscent
import Tests.UniformRowKL
import Tests.BarrierObjective
import Tests.BarrierGradient
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierAscentCanary

open BanditRLProof.PolicyGradient Tests.UniformRowKLCanary Tests.BarrierObjectiveCanary Tests.BarrierGradientCanary

abbrev stationaryLoop : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)
def rewardRow (x : Unit × Bool) : ℝ := if x.2 then 1 else 0
def initLogits : Unit → Bool → ℝ := 0
def baseValue := logitReturn stationaryLoop (Measure.dirac ()) (1/2) rewardRow

theorem row_range (x : Unit × Bool) : rewardRow x ∈ Set.Icc (0:ℝ) 1 := by
  unfold rewardRow
  split <;> simp

theorem same_derivative (κ : ℝ) (a : Bool) :
    tableGradient (barrierObjective baseValue κ) initLogits () a =
      tableGradient baseValue initLogits () a := by
  letI := softmax_table_markov initLogits
  have h := barrier_advantage stationaryLoop (Measure.dirac ()) (1/2) (by norm_num)
    (by norm_num) rewardRow row_range κ initLogits () a
  unfold baseValue
  rw [h]
  unfold tableGradient
  rw [(lemma_10_2 stationaryLoop (Measure.dirac ()) (1/2) (by norm_num)
    (by norm_num) rewardRow row_range initLogits () a).deriv]
  norm_num [initLogits,softmaxProbability,softmaxDenominator]

theorem same_first_step (κ η : ℝ) :
    gradientTrajectory (barrierObjective baseValue κ) η initLogits 1 =
      gradientTrajectory baseValue η initLogits 1 := by
  funext s a
  cases s
  change initLogits () a + η * tableGradient (barrierObjective baseValue κ) initLogits () a =
    initLogits () a + η * tableGradient baseValue initLogits () a
  rw [same_derivative]

theorem paused_regularized (κ : ℝ) (t : ℕ) (a : Bool) :
    gradientTrajectory (barrierObjective baseValue κ) 0 initLogits (t+1) () a =
      gradientTrajectory (barrierObjective baseValue κ) 0 initLogits t () a := by
  have h := barrier_ascent_entry stationaryLoop (Measure.dirac ()) (1/2) (by norm_num)
    (by norm_num) rewardRow row_range κ 0 initLogits t () a
  simpa only [zero_mul,add_zero,baseValue] using h

end Tests.BarrierAscentCanary
