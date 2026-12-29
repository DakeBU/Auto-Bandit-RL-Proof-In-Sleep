import BanditRLProof.OnlineValidationIndex
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineValidationIndexCanary

open BanditRL.OnlineRisk

def wrongBit (v z : Bool) : ℝ := if v = z then 0 else 1

def trainBits (i ω : Bool) : Bool := if i then ω else !ω

theorem binary_joint : Measurable (Function.uncurry wrongBit) := measurable_of_countable _

theorem binary_bounds (v z) : wrongBit v z ∈ Set.Icc (0:ℝ) 1 := by
  unfold wrongBit
  split <;> simp

theorem train_meas (i) : Measurable (trainBits i) := Measurable.of_discrete

theorem one_observation (v z : Bool) :
    sampleRisk wrongBit (fun _ : Fin 1 => z) v = wrongBit v z := by
  simp [sampleRisk, empirical]

theorem single_holdout (ω z : Bool) :
    heldOutModel wrongBit trainBits 1 (ω,fun _ => z) = z := by
  have h := validate_by_index wrongBit trainBits 1 (ω,fun _ => z) (ω == z)
  dsimp only at h
  rw [one_observation, one_observation] at h
  have ht : trainBits (ω == z) ω = z := by cases ω <;> cases z <;> rfl
  rw [ht] at h
  by_contra hn
  norm_num [wrongBit, hn] at h

theorem index_measurable (T : ℕ) : Measurable (validationIndex wrongBit trainBits T) :=
  measurable_validation_index wrongBit binary_joint trainBits train_meas T

theorem output_measurable (T : ℕ) : Measurable (heldOutModel wrongBit trainBits T) :=
  measurable_held_out wrongBit binary_joint trainBits train_meas T

end Tests.OnlineValidationIndexCanary
