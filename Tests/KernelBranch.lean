import BanditRLProof.RL.KernelBranch
import Tests.KernelContinuation
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelBranchCanary

open BanditRLProof.RL.AngularLower Tests.KernelContinuationCanary

theorem no_symbols {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) (w : Fin d → ℝ) (F : (ℕ → ↥D) → ℝ) :
    signBranch x₀ κ w [] F = F (fun _ => x₀) := by rw [signBranch]

theorem newest_first {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) (w : Fin d → ℝ) (F : (ℕ → ↥D) → ℝ) :
    signBranch x₀ κ w [false,true] F =
      signBranch x₀ κ w [true] (fun s => ∫ x, nextValue w false F s x ∂κ [true] s) :=
  sign_branch_step _ _ _ _ _ _

theorem last_draw {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (F : (ℕ → ↥D) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ s, |F s| ≤ C) :
    (∫ ω, prefixWeight x₀ f w ω [true,false] * F (pastActions x₀ f ω [true,false])
      ∂seedCube 2) =
      ∫ ω, prefixWeight x₀ f w ω [false] *
        (∫ x, nextValue w true F (pastActions x₀ f ω [false]) x
          ∂κ [false] (pastActions x₀ f ω [false])) ∂seedCube 2 :=
  tape_branch_step x₀ f hf κ he w hu 1 true [false] (by decide) F hF C hC

theorem all_draws {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) :
    signBranch x₀ κ w [false,true] (fun _ => 1) =
      ∫ ω, prefixWeight x₀ f w ω [false,true] ∂seedCube 2 := by
  simpa only [mul_one] using branch_tape x₀ f hf κ he w hu 1 [false,true]
    (by decide) (fun _ => 1) measurable_const 1 (by intros;norm_num)

theorem third_requires_more : ¬ [true,false,true].length ≤ 1 + 1 := by decide

end Tests.KernelBranchCanary
