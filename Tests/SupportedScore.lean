import BanditRLProof.RL.SupportedScore
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace Tests.SupportedScoreCanary

open BanditRLProof.PolicyGradient

def chance (z : ℝ) : ℝ := z^2/(1+z^2)

theorem chance_range (z : ℝ) : chance z ∈ Set.Icc 0 1 := by
  unfold chance
  have h : 0 < 1+z^2 := by positivity
  exact ⟨by positivity, (div_le_iff₀ h).mpr (by linarith)⟩

def trial (z : ℝ) : Measure Bool :=
  ENNReal.ofReal (chance z) • Measure.dirac true +
    ENNReal.ofReal (1-chance z) • Measure.dirac false

instance trial_prob (z : ℝ) : IsProbabilityMeasure (trial z) := by
  constructor
  simp only [trial, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add (chance_range z).1 (sub_nonneg.mpr (chance_range z).2)]
  simp

def draw (z : ℝ) : Kernel Unit Bool := Kernel.const _ (trial z)

instance draw_markov (z) : IsMarkovKernel (draw z) := by unfold draw; infer_instance

theorem draw_mass (z : ℝ) (x : Unit × Bool) :
    (draw z x.1).real {x.2} = if x.2 then chance z else 1-chance z := by
  rcases x with ⟨_,_|_⟩ <;>
    simp [draw, trial, Measure.real, ENNReal.toReal_ofReal (chance_range z).1,
      ENNReal.toReal_ofReal (sub_nonneg.mpr (chance_range z).2)]

theorem opening (L : ℝ →L[ℝ] ℝ)
    (h : HasFDerivAt (fun u => (draw u ()).real {true}) L 0) : L = 0 := by
  apply zero_entry_derivative draw 0 ((),true) _ h
  rw [draw_mass]
  norm_num [chance]

theorem absent_score : supportedScore draw 0 ((),true) = 0 := by
  unfold supportedScore
  rw [draw_mass]
  norm_num [chance]

theorem later_positive (z : ℝ) (hz : z ≠ 0) : 0 < (draw z ()).real {true} := by
  change 0 < (draw z ((),true).1).real {((),true).2}
  rw [draw_mass]
  change 0 < z^2/(1+z^2)
  positivity

end Tests.SupportedScoreCanary
