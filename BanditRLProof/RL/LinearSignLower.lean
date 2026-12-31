import BanditRLProof.RL.LinearSignInstance

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Give one prior for all admissible horizons and measurable seeded policies.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def signPolicyBound {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (D : Set (Fin d → ℝ)) (ρ : Measure (Fin d → ℝ))
    (ν : Measure Ω) (X : Ω → List Bool → Fin d → ℝ) (n : ℕ) : Prop :=
  (∀ᵐ w ∂ρ, Integrable (fun ω => vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n) ν ∧
      ∀ ω, (∀ h, 0 < vectorMass d (X ω) w h) ∧
        BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool n))
        (fun h => vectorMass d (X ω) w h.toList) ∧
      ∀ h b, vectorMass d (X ω) w (b::h) / vectorMass d (X ω) w h =
        (signExperiment (w ⬝ᵥ X ω h)).real {b}) ∧
    Integrable (fun w => ∫ ω, vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂ν) ρ ∧
    (d:ℝ)*Real.sqrt n/2500 ≤ ∫ w, ∫ ω, vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂ν ∂ρ

theorem sign_bound_rate {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d) (n : ℕ) (hn : max (256:ℝ) ((d:ℝ)^2/16) ≤ n) :
    (d:ℝ)*Real.sqrt n/2500 ≤
      ∫ w, ∫ ω, vectorRisk d (X ω) w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)) n ∂ν ∂pairPrior d := by
  obtain ⟨h₀,h₁⟩ := max_le_iff.mp hn
  have hn' : 1 ≤ n := by exact_mod_cast (show (1:ℝ) ≤ n by linarith only [h₀])
  refine le_trans ?_ (vector_model_rate d hd ν X hX hx n hn' (by linarith only [h₁]))
  exact div_le_div_of_nonneg_left (by positivity) (by norm_num) (by norm_num)

theorem pair_sign_policy {Ω : Type*} [MeasurableSpace Ω] (d : ℕ) (hd : 2 ≤ d)
    (ν : Measure Ω) [IsProbabilityMeasure ν]
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d) (n : ℕ) (hn : max (256:ℝ) ((d:ℝ)^2/16) ≤ n) :
    signPolicyBound d (pairChoices d) (pairPrior d) ν X n := by
  refine ⟨?_,vector_true_integrable d hd ν X hX hx n,sign_bound_rate d hd ν X hX hx n hn⟩
  filter_upwards [pair_prior_range d] with w hw
  refine ⟨vector_seed_integrable d hd ν X hX hx w hw n,fun ω => ?_⟩
  exact ⟨vector_mass_pos d hd (X ω) (hx ω) w hw,
    vector_mass_distribution d hd (X ω) (hx ω) w hw n,
    vector_mass_next d hd (X ω) (hx ω) w hw⟩

theorem seeded_vector_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ (D : Set (Fin d → ℝ)) (ρ : Measure (Fin d → ℝ)), signInstance d D ρ ∧
      ∀ (Ω : Type*) [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
        (X : Ω → List Bool → Fin d → ℝ), (∀ h, Measurable (fun ω => X ω h)) →
        (∀ ω h, X ω h ∈ D) → ∀ n : ℕ, max (256:ℝ) ((d:ℝ)^2/16) ≤ n →
          signPolicyBound d D ρ ν X n := by
  refine ⟨pairChoices d,pairPrior d,pair_sign_instance d hd,?_⟩
  intro Ω _ ν _ X hX hx n hn
  exact pair_sign_policy d hd ν X hX hx n hn

end BanditRLProof.RL.AngularLower
