import BanditRLProof.RL.ActionPrefixWeight
import Tests.ActionTapeLaw
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.ActionPrefixWeightCanary

open BanditRLProof.RL.AngularLower Tests.ActionTapeLawCanary

theorem empty_prefix {D : Set (Fin 2 → ℝ)} (x₀ : ↥D) (w : Fin 2 → ℝ) (ω : Fin 1 → I) :
    prefixWeight x₀ (fun _ _ _ => x₀) w ω [] = 1 := rfl

theorem first_prefix {D : Set (Fin 2 → ℝ)} (x₀ : ↥D) (w : Fin 2 → ℝ) (ω : Fin 1 → I) :
    prefixWeight x₀ (fun _ _ _ => x₀) w ω [true] = BanditRLProof.FixedRegression.signMass (w ⬝ᵥ x₀.val) true := by
  rw [prefix_weight_step,empty_prefix,one_mul]
  rfl

theorem prefix_current {D : Set (Fin 2 → ℝ)} (x₀ : ↥D) (w : Fin 2 → ℝ) (ω : Fin 3 → I)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (z : I) :
    prefixWeight x₀ f w (Function.update ω 2 z) [true,false] =
      prefixWeight x₀ f w ω [true,false] :=
  prefix_weight_update _ _ _ _ _ _ (by decide) _

theorem seed_measurable_prefix {D : Set (Fin 3 → ℝ)} (x₀ : ↥D) (w : Fin 3 → ℝ) :
    Measurable (fun ω : Fin 2 → I => prefixWeight x₀ (fun _ _ _ => x₀) w ω [false]) :=
  prefix_weight_measurable x₀ _ (fun _ => measurable_const) w 1 _

end Tests.ActionPrefixWeightCanary
