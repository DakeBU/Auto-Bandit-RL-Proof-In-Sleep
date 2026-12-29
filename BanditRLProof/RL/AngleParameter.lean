import BanditRLProof.RL.AngleObservation
import BanditRLProof.RL.AngleCompactChoices
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Push the angle distribution forward to a parameter law.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def pairPrior (d : ℕ) : Measure (Fin d → ℝ) :=
  (angularPrior (d/2)).map (pairWeight d)

theorem pair_prior_probability (d : ℕ) : IsProbabilityMeasure (pairPrior d) := by
  letI : IsProbabilityMeasure (angularPrior (d/2)) := angular_probability (d/2)
  exact Measure.isProbabilityMeasure_map (pair_weight_continuous d).measurable.aemeasurable

theorem pair_parameter_compact (d : ℕ) : IsCompact (Set.range (pairWeight d)) := by
  let c : ℝ := (2*((d/2:ℕ):ℝ))⁻¹
  have he : Set.range (pairWeight d) = (fun x : Fin d → ℝ => c • x) '' pairChoices d := by
    ext w
    constructor
    · rintro ⟨θ,rfl⟩
      exact ⟨pairVector d θ,⟨θ,rfl⟩,rfl⟩
    · rintro ⟨x,⟨θ,rfl⟩,rfl⟩
      exact ⟨θ,rfl⟩
  rw [he]
  exact (pair_choices_compact d).image (continuous_const.smul continuous_id)

theorem pair_prior_range (d : ℕ) :
    ∀ᵐ w ∂pairPrior d, w ∈ Set.range (pairWeight d) := by
  unfold pairPrior
  rw [ae_map_iff (pair_weight_continuous d).measurable.aemeasurable
    (show MeasurableSet {w | w ∈ Set.range (pairWeight d)} from
      (pair_parameter_compact d).measurableSet)]
  exact Filter.Eventually.of_forall fun θ => ⟨θ,rfl⟩

theorem pair_prior_integral (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) :
    (∫ w, f w ∂pairPrior d) = ∫ θ, f (pairWeight d θ) ∂angularPrior (d/2) := by
  exact integral_map (pair_weight_continuous d).measurable.aemeasurable
    hf.aestronglyMeasurable

theorem pair_prior_integrable (d : ℕ) (f : (Fin d → ℝ) → ℝ) (hf : Measurable f) :
    Integrable f (pairPrior d) ↔
      Integrable (fun θ => f (pairWeight d θ)) (angularPrior (d/2)) := by
  exact integrable_map_measure hf.aestronglyMeasurable
    (pair_weight_continuous d).measurable.aemeasurable

end BanditRLProof.RL.AngularLower
