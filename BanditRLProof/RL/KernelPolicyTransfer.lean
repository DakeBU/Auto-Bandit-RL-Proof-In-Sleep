import BanditRLProof.RL.KernelRisk
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Transfer the seed lower bound to a measurable policy on full finite histories.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def signKernelBound {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (κ : List Bool → Kernel (ℕ → ↥D) ↥D) (n : ℕ) : Prop :=
  (∀ᵐ w ∂ρ, (∀ h : List.Vector Bool n, 0 < signBranch x₀ κ w h.toList (fun _ => 1)) ∧
        BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool n))
          (fun h => signBranch x₀ κ w h.toList (fun _ => 1))) ∧
    Integrable (fun w => kernelRisk x₀ κ w n) ρ ∧
    (d:ℝ)*Real.sqrt n/2500 ≤ ∫ w, kernelRisk x₀ κ w n ∂ρ

theorem kernel_paths_ae {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ) :
    ∀ᵐ w ∂ρ, (∀ h : List.Vector Bool n, 0 < signBranch x₀ κ w h.toList (fun _ => 1)) ∧
        BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool n))
          (fun h => signBranch x₀ κ w h.toList (fun _ => 1)) := by
  filter_upwards [hρ.2.2.2.2] with w hw
  have hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2 := fun x hx => (hw.2 x hx).1
  exact ⟨sign_branch_positive x₀ f hf κ he w hu n,
    sign_branch_distribution x₀ f hf κ he w hu n⟩

theorem kernel_seed_ae {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ) :
    (fun w => kernelRisk x₀ κ w n) =ᵐ[ρ] (fun w => ∫ ω, vectorRisk d (fun k => (tapedAction x₀ f ω k).val) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂seedCube (n+1)) := by
  filter_upwards [hρ.2.2.2.2] with w hw
  exact kernel_risk_tape x₀ f hf κ he w (fun x hx => (hw.2 x hx).1) hw.1.csSup_eq n

theorem kernel_seed_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ)
    (hi : Integrable (fun w => ∫ ω, vectorRisk d (fun k => (tapedAction x₀ f ω k).val) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂seedCube (n+1)) ρ) :
    Integrable (fun w => kernelRisk x₀ κ w n) ρ := by
  exact hi.congr (kernel_seed_ae x₀ ρ hρ f hf κ he n).symm

theorem kernel_seed_rate {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ)
    (hl : (d:ℝ)*Real.sqrt n/2500 ≤ ∫ w, ∫ ω, vectorRisk d (fun k => (tapedAction x₀ f ω k).val) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂seedCube (n+1) ∂ρ) :
    (d:ℝ)*Real.sqrt n/2500 ≤ ∫ w, kernelRisk x₀ κ w n ∂ρ := by
  rw [integral_congr_ae (kernel_seed_ae x₀ ρ hρ f hf κ he n)]
  exact hl

theorem kernel_policy_transfer {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ)
    (hb : signPolicyBound d D ρ (seedCube (n+1))
      (fun ω k => (tapedAction x₀ f ω k).val) n) :
    signKernelBound x₀ ρ κ n := by
  exact ⟨kernel_paths_ae x₀ ρ hρ f hf κ he n,
    kernel_seed_integrable x₀ ρ hρ f hf κ he n hb.2.1,
    kernel_seed_rate x₀ ρ hρ f hf κ he n hb.2.2⟩

end BanditRLProof.RL.AngularLower
