import BanditRLProof.RL.KernelPolicyLower
import Tests.KernelPolicyTransfer
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelPolicyLowerCanary

open BanditRLProof.RL.AngularLower Tests.KernelPolicyTransferCanary

theorem all_kernels {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] (n : ℕ)
    (hseed : ∀ X : (Fin (n+1) → I) → List Bool → Fin d → ℝ,
      (∀ h, Measurable (fun ω => X ω h)) → (∀ ω h, X ω h ∈ D) →
        signPolicyBound d D ρ (seedCube (n+1)) X n) :
    (d:ℝ)*Real.sqrt n/2500 ≤ ∫ w, kernelRisk x₀ κ w n ∂ρ :=
  (kernel_policy_bound x₀ ρ hρ κ n hseed).2.2

theorem first_dimension_pair :
    ∃ (D : Set (Fin 2 → ℝ)) (ρ : Measure (Fin 2 → ℝ)), signInstance 2 D ρ ∧
      ∀ (x₀ : ↥D) (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)], signKernelBound x₀ ρ κ 256 := by
  obtain ⟨D,ρ,hρ,hb⟩ := kernel_vector_lower 2 (by decide)
  exact ⟨D,ρ,hρ,fun x₀ κ _ => hb x₀ κ 256 (by norm_num)⟩

theorem same_prior_twice :
    ∃ (D : Set (Fin 3 → ℝ)) (ρ : Measure (Fin 3 → ℝ)), signInstance 3 D ρ ∧
      ∀ (x y : ↥D) (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
        (η : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (η h)],
        signKernelBound x ρ κ 256 ∧ signKernelBound y ρ η 257 := by
  obtain ⟨D,ρ,hρ,hb⟩ := kernel_vector_lower 3 (by decide)
  exact ⟨D,ρ,hρ,fun x y κ _ η _ => ⟨hb x κ 256 (by norm_num),hb y η 257 (by norm_num)⟩⟩

theorem dimension_dominates :
    ∃ (D : Set (Fin 68 → ℝ)) (ρ : Measure (Fin 68 → ℝ)), signInstance 68 D ρ ∧
      ∀ (x₀ : ↥D) (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)], signKernelBound x₀ ρ κ 289 := by
  obtain ⟨D,ρ,hρ,hb⟩ := kernel_vector_lower 68 (by decide)
  exact ⟨D,ρ,hρ,fun x₀ κ _ => hb x₀ κ 289 (by norm_num)⟩

theorem prior_threshold : ¬ max (256:ℝ) ((68:ℝ)^2/16) ≤ 288 := by norm_num

theorem scalar_exclusion : ¬ (2:ℕ) ≤ 1 := by decide

end Tests.KernelPolicyLowerCanary
