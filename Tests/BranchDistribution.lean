import BanditRLProof.RL.BranchDistribution
import Tests.PrefixDistribution
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.BranchDistributionCanary

open BanditRLProof.RL.AngularLower Tests.PrefixDistributionCanary

theorem branch_one {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) (h : List.Vector Bool 1) :
    signBranch x₀ κ w h.toList (fun _ => 1) = ∫ ω, prefixWeight x₀ f w ω h.toList ∂seedCube 2 :=
  sign_branch_probability _ _ hf _ he _ hu 1 _

theorem branch_two_positive {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) :
    0 < signBranch x₀ κ w [true,false] (fun _ => 1) :=
  sign_branch_positive x₀ f hf κ he w hu 2 ⟨[true,false],rfl⟩

theorem two_symbol_law {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) :
    BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool 2))
      (fun h => signBranch x₀ κ w h.toList (fun _ => 1)) :=
  sign_branch_distribution _ _ hf _ he _ hu 2

end Tests.BranchDistributionCanary
