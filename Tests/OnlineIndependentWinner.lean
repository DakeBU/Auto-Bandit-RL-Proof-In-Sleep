import BanditRLProof.OnlineIndependentWinner
import Tests.OnlineValidationIndex
import Tests.OnlineValidationSections
import Tests.OnlineIndependentValidation
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineIndependentWinnerCanary

open BanditRL.OnlineRisk Tests.OnlineValidationIndexCanary Tests.OnlineValidationSectionsCanary Tests.OnlineIndependentValidationCanary

theorem realized_winner (ω z : Bool) (ε : ℝ)
    (h : (ω,fun _ => z) ∈ validationSuccess (Measure.dirac true) wrongBit trainBits 1 ε) :
    population (Measure.dirac true) wrongBit z ≤
      population (Measure.dirac true) wrongBit ω + ε := by
  have a := on_validation_success _ _ _ _ _ _ h true
  rw [single_holdout] at a
  exact a

theorem realized_error :
    (false,fun _ : Fin 1 => false) ∉
      validationSuccess (Measure.dirac true) wrongBit trainBits 1 0 := by
  intro h
  have h' := on_validation_success _ _ _ _ _ _ h false
  rw [single_holdout] at h'
  norm_num [population, trainBits, wrongBit] at h'

theorem output_bound (P ρ : Measure Bool)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] (T : ℕ) (ht : 0 < T)
    (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) :
    1 - δ ≤ (P.prod (Measure.pi (fun _ : Fin T => ρ))).real
      {p | ∀ i, population ρ wrongBit (heldOutModel wrongBit trainBits T p) ≤
        population ρ wrongBit (trainBits i p.1) +
          2 * Real.sqrt (2 * Real.log (4/δ) / T)} := by
  simpa [show (2:ℝ)*2 = 4 by norm_num] using (independent_winner P ρ wrongBit binary_joint binary_bounds
    trainBits train_meas T ht δ hd hl).2

theorem pure_label (ω : Bool) :
    population (Measure.dirac true) wrongBit
      (heldOutModel wrongBit trainBits 1 (ω,fun _ => true)) = 0 := by
  rw [single_holdout]
  simp [population, wrongBit]

end Tests.OnlineIndependentWinnerCanary
