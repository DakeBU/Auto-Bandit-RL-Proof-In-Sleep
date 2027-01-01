import BanditRLProof.RL.OccupationContinuity
import Tests.PolicyIncrement
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.OccupationContinuityCanary

open BanditRLProof.PolicyGradient Tests.PolicyIncrementCanary

def p (z : ℝ) : ℝ := (1 + z / (1 + z^2))/2

theorem p_range (z : ℝ) : p z ∈ Set.Icc 0 1 := by
  unfold p
  have hp : 0 < 1 + z^2 := by positivity
  have hi : z / (1 + z^2) ≤ 1 := (div_le_iff₀ hp).mpr (by nlinarith [sq_nonneg (z-1)])
  have lo : -1 ≤ z / (1 + z^2) := (le_div_iff₀ hp).mpr (by nlinarith [sq_nonneg (z+1)])
  constructor <;> linarith

def binary (z : ℝ) : Measure Bool :=
  ENNReal.ofReal (p z) • Measure.dirac true + ENNReal.ofReal (1 - p z) • Measure.dirac false

instance binary_prob (z : ℝ) : IsProbabilityMeasure (binary z) := by
  constructor
  simp only [binary, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (p_range z).1 (sub_nonneg.mpr (p_range z).2)]
  simp

def wave (z : ℝ) : Kernel Bool Bool := Kernel.const _ (binary z)

instance wave_markov (z) : IsMarkovKernel (wave z) := by unfold wave; infer_instance

theorem wave_entry (z : ℝ) (s a : Bool) :
    (wave z s).real {a} = if a then p z else 1 - p z := by
  cases a <;> simp [wave, binary, Measure.real, ENNReal.toReal_ofReal (p_range z).1,
    ENNReal.toReal_ofReal (sub_nonneg.mpr (p_range z).2)]

theorem wave_cont (z : ℝ) (s a : Bool) : ContinuousAt (fun u => (wave u s).real {a}) z := by
  simp_rw [wave_entry]
  have hc : ContinuousAt p z := by
    unfold p
    fun_prop (disch := positivity)
  cases a
  · exact continuousAt_const.sub hc
  · exact hc

theorem wave_objective (z : ℝ) (μ : Measure Bool) [IsProbabilityMeasure μ] :
    ContinuousAt (fun u => primalCost μ (stateValue track (wave u) previous (1/2))) z :=
  objective_continuous track μ (1/2) (by norm_num) (by norm_num) wave z
    (wave_cont z) previous previous_range

theorem wave_states (z : ℝ) (s : Bool) :
    ContinuousAt (fun u => visits (planMass track (1/2) (binary 0) (wave u)) s) z :=
  visits_continuous track _ _ (by norm_num) (by norm_num) wave z (wave_cont z) s

theorem wave_pairs (z : ℝ) (x : Bool × Bool) :
    ContinuousAt (fun u => planMass track 0 (binary 0) (wave u) x) z :=
  masses_continuous track _ _ le_rfl zero_lt_one wave z (wave_cont z) x

end Tests.OccupationContinuityCanary
