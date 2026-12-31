import BanditRLProof.RL.WeightedActionKernel
import Tests.KernelAverage
import Tests.WeightedTape
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.WeightedActionKernelCanary

open BanditRLProof.RL.AngularLower Tests.KernelAverageCanary Tests.WeightedTapeCanary

theorem resample_second {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ)
    (ω : Fin 2 → I) (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G)) :
    (∫ z, prefixWeight x₀ f w (Function.update ω 1 z) [true] *
      G (pastActions x₀ f (Function.update ω 1 z) [true])
        (tapedAction x₀ f (Function.update ω 1 z) [true]) ∂volume) =
    ∫ z, prefixWeight x₀ f w (Function.update ω 1 z) [true] *
      (∫ x, G (pastActions x₀ f (Function.update ω 1 z) [true]) x
        ∂κ [true] (pastActions x₀ f (Function.update ω 1 z) [true])) ∂volume :=
  weighted_resample x₀ f hf w κ he ω [true] (by decide) G hg

theorem resample_first {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G))
    (C : ℝ) (hC : ∀ s x, |G s x| ≤ C) :
    (∫ ω, prefixWeight x₀ f w ω [] *
      G (pastActions x₀ f ω []) (tapedAction x₀ f ω []) ∂seedCube 1) =
    ∫ ω, prefixWeight x₀ f w ω [] *
      (∫ x, G (pastActions x₀ f ω []) x ∂κ [] (pastActions x₀ f ω [])) ∂seedCube 1 :=
  weighted_action_kernel x₀ f hf w hu κ he 0 [] (by decide) G hg C hC

end Tests.WeightedActionKernelCanary
