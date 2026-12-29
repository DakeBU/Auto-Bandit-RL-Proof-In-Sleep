import BanditRLProof.RL.KernelPolicyTransfer

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Obtain the fixed prior sign lower bound for this finite history kernel model in dimensions at least two.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem kernel_policy_bound {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] (n : ℕ)
    (hseed : ∀ X : (Fin (n+1) → I) → List Bool → Fin d → ℝ,
      (∀ h, Measurable (fun ω => X ω h)) → (∀ ω h, X ω h ∈ D) →
        signPolicyBound d D ρ (seedCube (n+1)) X n) :
    signKernelBound x₀ ρ κ n := by
  obtain ⟨f,hf,he⟩ := action_sampler hρ.1 hρ.2.1 κ
  exact kernel_policy_transfer x₀ ρ hρ f hf κ he n
    (hseed _ (vector_tape_measurable x₀ f hf n) (fun ω h => (tapedAction x₀ f ω h).property))

theorem kernel_vector_lower (d : ℕ) (hd : 2 ≤ d) :
    ∃ (D : Set (Fin d → ℝ)) (ρ : Measure (Fin d → ℝ)), signInstance d D ρ ∧
      ∀ (x₀ : ↥D) (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
        (n : ℕ), max (256:ℝ) ((d:ℝ)^2/16) ≤ n → signKernelBound x₀ ρ κ n := by
  obtain ⟨D,ρ,hρ,hb⟩ := seeded_vector_lower.{0} d hd
  refine ⟨D,ρ,hρ,?_⟩
  intro x₀ κ _ n hn
  letI := seed_cube_probability (n+1)
  exact kernel_policy_bound x₀ ρ hρ κ n
    (fun X hX hx => hb _ (seedCube (n+1)) X hX hx n hn)

end BanditRLProof.RL.AngularLower
