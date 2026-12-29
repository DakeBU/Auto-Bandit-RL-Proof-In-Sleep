import BanditRLProof.RL.LinearSignLower
import Tests.LinearSignInstance
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearSignLowerCanary

open BanditRLProof.RL.AngularLower Tests.LinearSignInstanceCanary

theorem odd_uniform_rate (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℝ → List Bool → Fin 3 → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 3) :
    3*Real.sqrt 256/2500 ≤ ∫ w, ∫ ω, vectorRisk 3 (X ω) w
      (sSup ((fun x => w ⬝ᵥ x) '' pairChoices 3)) 256 ∂ν ∂pairPrior 3 := by
  simpa using sign_bound_rate 3 (by decide) ν X hX hx 256 (by norm_num)

theorem exact_book_boundary (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℝ → List Bool → Fin 64 → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 64) :
    signPolicyBound 64 (pairChoices 64) (pairPrior 64) ν X 256 :=
  pair_sign_policy 64 (by decide) ν X hX hx 256 (by norm_num)

theorem next_square (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (X : ℝ → List Bool → Fin 68 → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices 68) :
    signPolicyBound 68 (pairChoices 68) (pairPrior 68) ν X 289 :=
  pair_sign_policy 68 (by decide) ν X hX hx 289 (by norm_num)

theorem one_short : ¬ max (256:ℝ) ((68:ℝ)^2/16) ≤ (288:ℝ) := by norm_num

theorem common_instance :
    ∃ (D : Set (Fin 3 → ℝ)) (ρ : Measure (Fin 3 → ℝ)), signInstance 3 D ρ ∧
      ∀ (ν : Measure ℝ) [IsProbabilityMeasure ν]
        (X : ℝ → List Bool → Fin 3 → ℝ), (∀ h, Measurable (fun ω => X ω h)) →
        (∀ ω h, X ω h ∈ D) → ∀ n : ℕ, 256 ≤ n →
          signPolicyBound 3 D ρ ν X n := by
  obtain ⟨D,ρ,hi,h⟩ := seeded_vector_lower 3 (by decide)
  refine ⟨D,ρ,hi,?_⟩
  intro ν _ X hX hx n hn
  apply h ℝ ν X hX hx n
  have h₀ : (256:ℝ) ≤ n := by exact_mod_cast hn
  exact max_le h₀ (le_trans (by norm_num) h₀)

end Tests.LinearSignLowerCanary
