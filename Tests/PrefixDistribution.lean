import BanditRLProof.RL.PrefixDistribution
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.PrefixDistributionCanary

open BanditRLProof.RL.AngularLower

theorem unbounded_extension {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) :
    prefixWeight x₀ f w ω [false,true] + prefixWeight x₀ f w ω [true,true] =
      prefixWeight x₀ f w ω [true] :=
  prefix_weight_split _ _ _ _ _

theorem overrun_sum {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D) (f : List Bool → (ℕ → ↥D) → I → ↥D) (w : Fin d → ℝ) (ω : Fin 1 → I) :
    ∑ h : List.Vector Bool 3, prefixWeight x₀ f w ω h.toList = 1 :=
  prefix_weight_one _ _ _ _ _

theorem past_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2) :
    Integrable (fun ω => prefixWeight x₀ f w ω [false,true]) (seedCube 2) :=
  prefix_weight_integrable _ _ hf _ hu _ _

end Tests.PrefixDistributionCanary
