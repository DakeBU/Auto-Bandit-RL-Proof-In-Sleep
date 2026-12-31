import BanditRLProof.RL.KernelRisk
import Tests.PrefixDistribution
import Tests.BranchDistribution
import Tests.KernelTerminal
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelRiskCanary

open BanditRLProof.RL.AngularLower Tests.PrefixDistributionCanary Tests.BranchDistributionCanary Tests.KernelTerminalCanary

theorem one_term_finite {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (h : List.Vector Bool 1) :
    Integrable (fun ω => prefixWeight x₀ f w ω h.toList * ((1:ℝ)*(sSup ((fun x => w ⬝ᵥ x) '' D)) - vectorPay d (fun k => (tapedAction x₀ f ω k).val) w h.toList)) (seedCube 2) := by
  simpa only [Nat.cast_one] using kernel_term_integrable x₀ _ hf _ hu ht 1 h

theorem one_term_rule {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (h : List.Vector Bool 1) :
    signBranch x₀ κ w h.toList (terminalValue (D := D) w 1) =
      ∫ ω, prefixWeight x₀ f w ω h.toList * ((1:ℝ)*(sSup ((fun x => w ⬝ᵥ x) '' D)) - vectorPay d (fun k => (tapedAction x₀ f ω k).val) w h.toList) ∂seedCube 2 := by
  simpa only [Nat.cast_one] using kernel_term_tape x₀ _ hf _ he _ hu ht 1 h

theorem two_term_rule {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) :
    kernelRisk x₀ κ w 2 = ∫ ω, vectorRisk d (fun k => (tapedAction x₀ f ω k).val) w (sSup ((fun x => w ⬝ᵥ x) '' D)) 2 ∂seedCube 3 :=
  kernel_risk_tape _ _ hf _ he _ hu ht 2

theorem no_term {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) (w : Fin d → ℝ) : kernelRisk x₀ κ w 0 = 0 := by
  simp [kernelRisk,signBranch,terminalValue]

end Tests.KernelRiskCanary
