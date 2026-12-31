import BanditRLProof.RL.KernelPolicyTransfer
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelPolicyTransferCanary

open BanditRLProof.RL.AngularLower

theorem dirac_paths {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ) (x : ↥D) :
    ∀ᵐ w ∂ρ, ∀ h : List.Vector Bool 2,
      0 < signBranch x₀ (fun _ => Kernel.const _ (Measure.dirac x)) w h.toList (fun _ => 1) := by
  have hp := kernel_paths_ae x₀ ρ hρ (fun _ _ _ => x) (fun _ => measurable_const)
    (fun _ => Kernel.const _ (Measure.dirac x)) (by intros; simp) 2
  filter_upwards [hp] with w hw
  exact hw.1

theorem mean_integral_equal {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ) :
    (∫ w, kernelRisk x₀ κ w n ∂ρ) =
      ∫ w, ∫ ω, vectorRisk d (fun k => (tapedAction x₀ f ω k).val) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂seedCube (n+1) ∂ρ :=
  integral_congr_ae (kernel_seed_ae x₀ ρ hρ f hf κ he n)

theorem finite_from_seed {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ)
    (hb : signPolicyBound d D ρ (seedCube (n+1))
      (fun ω k => (tapedAction x₀ f ω k).val) n) :
    Integrable (fun w => kernelRisk x₀ κ w n) ρ :=
  kernel_seed_integrable x₀ ρ hρ f hf κ he n hb.2.1

theorem lower_from_seed {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ)
    (hb : signPolicyBound d D ρ (seedCube (n+1))
      (fun ω k => (tapedAction x₀ f ω k).val) n) :
    (d:ℝ)*Real.sqrt n/2500 ≤ ∫ w, kernelRisk x₀ κ w n ∂ρ :=
  kernel_seed_rate x₀ ρ hρ f hf κ he n hb.2.2

theorem normalized_from_seed {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (ρ : Measure (Fin d → ℝ)) (hρ : signInstance d D ρ)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (n : ℕ)
    (hb : signPolicyBound d D ρ (seedCube (n+1))
      (fun ω k => (tapedAction x₀ f ω k).val) n) :
    ∀ᵐ w ∂ρ, ∑ h : List.Vector Bool n, signBranch x₀ κ w h.toList (fun _ => 1) = 1 := by
  have hh := (kernel_policy_transfer x₀ ρ hρ f hf κ he n hb).1
  filter_upwards [hh] with w hw
  exact hw.2.2

end Tests.KernelPolicyTransferCanary
