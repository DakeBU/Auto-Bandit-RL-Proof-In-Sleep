import BanditRLProof.RL.BarrierCoverage
import Tests.BarrierStationarity
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierCoverageCanary

open BanditRLProof.PolicyGradient Tests.BarrierStationarityCanary

abbrev loopZero : Kernel (Unit × Bool) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)
def init : Unit → Bool → ℝ := 0
def noPay (_ : Unit × Bool) : ℝ := 0
abbrev law : Measure Unit := Measure.dirac ()
def zeroValue := logitReturn loopZero law (1/2) noPay

theorem zero_reward_bounds (x : Unit × Bool) : noPay x ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_rfl,zero_le_one⟩

theorem constant_value : zeroValue = fun _ => 0 := by
  ext z
  simp [zeroValue,logitReturn,expected,pathReturn,noPay]

theorem zero_entries (κ : ℝ) :
    tableGradient (barrierObjective zeroValue κ) init = 0 := by
  funext s a
  rw [constant_value, barrier_gradient _ _ _ (differentiableAt_const _)]
  norm_num [tableGradient,init,softmaxProbability,softmaxDenominator]

theorem stationary (κ : ℝ) :
    tableMagnitude (tableGradient (barrierObjective zeroValue κ) init) ≤ 0 := by
  rw [zero_entries]
  simp [tableMagnitude]

theorem zero_scaled (a : Bool) :
    letI := softmax_table_markov init
    law.real {()} * advantage loopZero noPay (1/2) (softmaxTable init) ((),a) ≤
      2 * 0 / (Fintype.card Unit : ℝ) :=
  small_barrier_advantage loopZero law (1/2) (by norm_num) (by norm_num)
    noPay zero_reward_bounds 0 0 init (stationary 0) (by norm_num) () a

end Tests.BarrierCoverageCanary
