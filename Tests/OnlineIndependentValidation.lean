import BanditRLProof.OnlineIndependentValidation
import Tests.OnlineValidationIndex
import Tests.OnlineValidationSections
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineIndependentValidationCanary

open BanditRL.OnlineRisk Tests.OnlineValidationIndexCanary Tests.OnlineValidationSectionsCanary

theorem negative_bound (P Q : Measure Bool) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    -1 ≤ (P.prod Q).real (∅ : Set (Bool × Bool)) := by
  apply event_from_slices P Q _ MeasurableSet.empty
  intro _
  exact le_trans (by norm_num : (-1:ℝ) ≤ 0) measureReal_nonneg

theorem fixed_validation_law (P : Measure Bool) [IsProbabilityMeasure P] :
    1 ≤ (P.prod (Measure.dirac true)).real {p | p.2 = true} := by
  apply event_from_slices P _ _ (measurableSet_eq_fun measurable_snd measurable_const)
  intro _
  simp [Measure.real]

theorem random_list_bound (P ρ : Measure Bool)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] (T : ℕ) (ht : 0 < T)
    (δ : ℝ) (hd : 0 < δ) (hl : δ < 1) :
    1 - δ ≤ (P.prod (Measure.pi (fun _ : Fin T => ρ))).real
      (validationSuccess ρ wrongBit trainBits T
        (2 * Real.sqrt (2 * Real.log (4/δ) / T))) := by
  simpa [show (2:ℝ)*2 = 4 by norm_num] using (independent_validation P ρ wrongBit binary_joint binary_bounds
    trainBits train_meas T ht δ hd hl).2

theorem random_list_half (P ρ : Measure Bool)
    [IsProbabilityMeasure P] [IsProbabilityMeasure ρ] :
    (1:ℝ)/2 ≤ (P.prod (Measure.pi (fun _ : Fin 1 => ρ))).real
      (validationSuccess ρ wrongBit trainBits 1 (2 * Real.sqrt (2 * Real.log 8))) := by
  have h := random_list_bound P ρ 1 (by decide) (1/2) (by norm_num) (by norm_num)
  norm_num at h ⊢
  exact h

end Tests.OnlineIndependentValidationCanary
