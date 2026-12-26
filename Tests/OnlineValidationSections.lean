import BanditRLProof.OnlineValidationSections
import Tests.OnlineValidationIndex
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineValidationSectionsCanary

open BanditRL.OnlineRisk Tests.OnlineValidationIndexCanary

theorem tie_measurable (ρ : Measure Bool) [IsProbabilityMeasure ρ] (T : ℕ) (ε : ℝ) :
    MeasurableSet (validationSuccess ρ wrongBit trainBits T ε) :=
  measurable_validation_success ρ wrongBit binary_joint trainBits train_meas T ε

theorem repeated_choices (ρ : Measure Bool) (T : ℕ) :
    validationSuccess ρ wrongBit (fun _ : Fin 3 => id) T 0 = Set.univ := by
  apply Set.eq_univ_of_forall
  intro p i _ j
  exact le_add_of_nonneg_right le_rfl

theorem no_candidates (ρ : Measure Bool) (ε : ℝ) :
    validationSuccess ρ wrongBit (fun i : Fin 0 => fun _ : Bool => i.elim0) 2 ε =
      Set.univ := by
  apply Set.eq_univ_of_forall
  intro _ i
  exact i.elim0

theorem zero_sample_failure :
    (true,fun _ : Fin 0 => false) ∉
      validationSuccess (Measure.dirac true) wrongBit trainBits 0 0 := by
  intro h
  have a := h false (fun i => by simp [sampleRisk, empirical]) true
  norm_num [population, trainBits, wrongBit] at a

theorem fixed_bit_list (ω : Bool) (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) :
    1 - δ ≤ (Measure.pi (fun _ : Fin 3 => Measure.dirac true)).real
      {z | (ω,z) ∈ validationSuccess (Measure.dirac true) wrongBit trainBits 3
        (2 * Real.sqrt (2 * Real.log (4/δ) / 3))} := by
  simpa [show (2:ℝ)*2 = 4 by norm_num] using validation_success_slice (Measure.dirac true) wrongBit
    (fun _ => Measurable.of_discrete) binary_bounds trainBits 3 (by decide) δ hd hl ω

end Tests.OnlineValidationSectionsCanary
