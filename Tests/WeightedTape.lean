import BanditRLProof.RL.WeightedTape
import Tests.KernelAverage
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.WeightedTapeCanary

open BanditRLProof.RL.AngularLower Tests.KernelAverageCanary

theorem single_prefix {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) :
    Integrable (fun ω => prefixWeight x₀ f w ω [false] * (-1)) (seedCube 1) :=
  weighted_prefix_integrable x₀ f hf w hu 0 [false] _ measurable_const 1 (by intros; norm_num)

theorem sampled_past {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) :
    Integrable (fun ω => prefixWeight x₀ f w ω [false,true] * 0) (seedCube 2) :=
  weighted_action_integrable x₀ f hf w hu 1 [false,true] (fun _ _ => 0)
    measurable_const 0 (by intros; simp)

theorem kernel_past {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] :
    Integrable (fun ω => prefixWeight x₀ f w ω [] *
      (∫ _ : ↥D, (2:ℝ) ∂κ [] (pastActions x₀ f ω []))) (seedCube 1) :=
  weighted_kernel_integrable x₀ f hf w hu κ 0 [] (fun _ _ => 2)
    measurable_const 2 (by intros; norm_num)

end Tests.WeightedTapeCanary
