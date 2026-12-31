import BanditRLProof.RL.LinearSeedRisk

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Integrate the vector risk over seeds and parameters.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem vector_seed_integrable {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (n : ℕ) :
    Integrable (fun ω => vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)) n) ν := by
  let c := sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)
  have h : Measurable (fun ω => vectorRisk d (X ω) w c n) :=
    (seed_vector_risk d X hX c n).comp (measurable_id.prodMk measurable_const)
  refine (integrable_const (n:ℝ)).mono' h.aestronglyMeasurable ?_
  filter_upwards with ω
  have hp := vector_risk_range d hd (X ω) (hx ω) w hw n
  rw [Real.norm_eq_abs,abs_of_nonneg hp.1]
  exact hp.2

theorem vector_average_integrable {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d) (n : ℕ) :
    Integrable (fun w => ∫ ω, vectorRisk d (X ω) w (1/2) n ∂ν) (pairPrior d) := by
  obtain ⟨A,hA,ha⟩ := read_pair_policy d X hX hx
  apply (pair_prior_integrable d _ (vector_mean_measurable d ν X hX n)).2
  have he (θ : Fin (d/2) → ℝ) (ω : Ω) :
      vectorRisk d (X ω) (pairWeight d θ) (1/2) n = angleRisk (A ω) θ n :=
    vector_risk_angle d hd _ _ (ha ω) _ _
  simp_rw [he]
  exact seed_average_integrable (by omega) ν A hA n

theorem vector_true_integrable {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d) (n : ℕ) :
    Integrable (fun w => ∫ ω, vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)) n ∂ν) (pairPrior d) := by
  apply (vector_average_integrable d hd ν X hX hx n).congr
  filter_upwards [pair_prior_range d] with w hw
  simp only [pair_best_value d hd w hw]

end BanditRLProof.RL.AngularLower
