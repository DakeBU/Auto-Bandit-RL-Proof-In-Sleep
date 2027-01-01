import BanditRLProof.RL.BarrierReturnCeiling
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.BarrierReturnCeilingCanary

open BanditRLProof.PolicyGradient

abbrev onlyState : Kernel (Unit × Unit) Unit :=
  Kernel.deterministic (fun _ => ()) (measurable_of_countable _)
abbrev startLaw : Measure Unit := Measure.dirac ()
def freeReward (_ : Unit × Unit) : ℝ := 0
def baseValue := logitReturn onlyState startLaw 0 freeReward
def shiftedStart (_ _ : Unit) : ℝ := 7

theorem free_range (x : Unit × Unit) : freeReward x ∈ Set.Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩

theorem only_uniform (z : Unit → Unit → ℝ) (s a : Unit) :
    softmaxProbability (z s) a = 1 / (Fintype.card Unit : ℝ) := by
  cases a
  simp [softmaxProbability,softmaxDenominator]

theorem bool_uniform (a : Bool) :
    softmaxProbability ((0:Unit → Bool → ℝ) ()) a = 1/2 := by
  rw [zero_table_uniform]
  norm_num

theorem full_unit (s : Unit) : 0 < startLaw.real {s} := by
  cases s
  rw [startLaw,measureReal_def,Measure.dirac_apply_of_mem (Set.mem_singleton ()),ENNReal.toReal_one]
  exact zero_lt_one

theorem reward_zero : baseValue = fun _ => 0 := by
  funext z
  simp [baseValue, logitReturn,expected,pathReturn,freeReward]

theorem ceiling_at_one (σ : Kernel Unit Unit) [IsMarkovKernel σ]
    (ho : stateValue onlyState σ freeReward 0 = topV onlyState freeReward 0) :
    primalCost startLaw (topV onlyState freeReward 0) ≤ 1 := by
  simpa using optimal_return_ceiling onlyState startLaw 0 le_rfl zero_lt_one freeReward free_range σ ho

theorem large_accuracy (σ : Kernel Unit Unit) [IsMarkovKernel σ]
    (ho : stateValue onlyState σ freeReward 0 = topV onlyState freeReward 0) :
    primalCost startLaw (topV onlyState freeReward 0) - baseValue shiftedStart ≤ 2 :=
  large_tolerance_gap onlyState startLaw 0 le_rfl zero_lt_one freeReward free_range σ ho 2
    (by norm_num) shiftedStart

end Tests.BarrierReturnCeilingCanary
