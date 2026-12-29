import BanditRLProof.RL.InitialOccupation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.InitialOccupationCanary

open BanditRLProof.PolicyGradient

def coin : Measure Bool :=
  ENNReal.ofReal (1/2) • Measure.dirac true + ENNReal.ofReal (1/2) • Measure.dirac false

instance coin_prob : IsProbabilityMeasure coin := by
  constructor
  simp only [coin, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

def restart : Kernel (Bool × Bool) Bool := Kernel.const _ (Measure.dirac false)

instance restart_ok : IsMarkovKernel restart := by unfold restart; infer_instance

def flip : Kernel Bool Bool := Kernel.const _ coin

instance flip_ok : IsMarkovKernel flip := by unfold flip; infer_instance

def bit (x : Bool × Bool) : ℝ := if x.2 then 1 else 0

theorem coin_mass (s : Bool) : coin.real {s} = 1/2 := by
  cases s <;> norm_num [Measure.real, coin, Measure.add_apply, Measure.smul_apply]

theorem bit_range (x : Bool × Bool) : bit x ∈ Set.Icc 0 1 := by
  unfold bit
  split <;> simp

theorem two_starts :
    expected (transition restart flip) (choose flip ∘ₘ coin) bit (1/2) =
      (1/2) * stateValue restart flip bit (1/2) false +
      (1/2) * stateValue restart flip bit (1/2) true := by
  rw [initial_objective restart flip coin _ (by norm_num) (by norm_num) bit bit_range]
  simp [primalCost, coin_mass, add_comm]

theorem unit_table :
    (∑ x, planMass restart (1/2) coin flip x) = 1 :=
  (average_flow restart flip (by norm_num) (by norm_num) coin).2.1

theorem twice_visits (x : Bool × Bool) :
    let ν := paths (transition restart flip) (choose flip ∘ₘ coin)
    (∫ ω, pathReturn (({x} : Set (Bool × Bool)).indicator 1) (1/2) ω ∂ν) =
      2 * planMass restart (1/2) coin flip x := by
  intro ν
  rw [discounted_pair restart flip coin (1/2) (by norm_num) (by norm_num) x]
  ring

end Tests.InitialOccupationCanary
