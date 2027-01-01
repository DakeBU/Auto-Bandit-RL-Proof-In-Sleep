import BanditRLProof.RL.LinearRiskIntegrable

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Transport the angular lower bound back to the vector problem.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem vector_risk_change {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (A : Ω → List Bool → Fin (d/2) → ℝ)
    (ha : ∀ ω h, pairVector d (A ω h) = X ω h) (n : ℕ) :
    (∫ w, ∫ ω, vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)) n ∂ν ∂pairPrior d) =
      ∫ θ, ∫ ω, angleRisk (A ω) θ n ∂ν ∂angularPrior (d/2) := by
  calc
    _ = (∫ w, ∫ ω, vectorRisk d (X ω) w (1/2) n ∂ν ∂pairPrior d) := by
      apply integral_congr_ae
      filter_upwards [pair_prior_range d] with w hw
      rw [pair_best_value d hd w hw]
    _ = _ := by
      rw [pair_prior_integral d _ (vector_mean_measurable d ν X hX n)]
      apply integral_congr_ae
      filter_upwards with θ
      apply integral_congr_ae
      filter_upwards with ω
      exact vector_risk_angle d hd _ _ (ha ω) _ _

theorem vector_model_rate {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d)
    (n : ℕ) (hn : 1 ≤ n) (ht : (d:ℝ)^2 ≤ 16*n) :
    (d:ℝ)*Real.sqrt n/20 ≤
      ∫ w, ∫ ω, vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)) n ∂ν ∂pairPrior d := by
  obtain ⟨A,hA,ha⟩ := read_pair_policy d X hX hx
  rw [vector_risk_change d hd ν X hX A ha n]
  exact random_angle_rate d n hd hn ht ν A hA

end BanditRLProof.RL.AngularLower
