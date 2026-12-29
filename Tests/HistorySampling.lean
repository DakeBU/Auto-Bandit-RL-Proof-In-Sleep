import BanditRLProof.RL.HistorySampling
import Tests.HistoryActions
import Tests.HistoryRandomness
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.HistorySamplingCanary

open BanditRLProof.RL.AngularLower Tests.HistoryActionsCanary Tests.HistoryRandomnessCanary

theorem odd_kernel (κ : List Bool → Kernel (ℕ → ↥(pairChoices 3)) ↥(pairChoices 3))
    [∀ h, IsMarkovKernel (κ h)] :
    ∃ f : List Bool → (ℕ → ↥(pairChoices 3)) → I → ↥(pairChoices 3),
      (∀ h, Measurable (Function.uncurry (f h))) ∧
      ∀ h s, (volume : Measure I).map (f h s) = κ h s :=
  action_sampler (pair_choices_nonempty _) (pair_choices_compact _) κ

theorem constant_choice (x₀ : ↥(pairChoices 2)) :
    Measurable (fun ω : Fin 1 → I =>
      (tapedAction x₀ (fun _ _ _ => x₀) ω []).val) :=
  vector_tape_measurable x₀ _ (fun _ => measurable_const) 0 []

end Tests.HistorySamplingCanary
