import BanditRLProof.RL.ActionPrefixBounds
import Tests.ActionTapeLaw
import Tests.ActionPrefixWeight
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.ActionPrefixBoundsCanary

open BanditRLProof.RL.AngularLower Tests.ActionTapeLawCanary Tests.ActionPrefixWeightCanary

theorem positive_extreme : BanditRLProof.FixedRegression.signMass (1/2) false ∈ Set.Ioc (0:ℝ) 1 :=
  sign_weight_interval _ (by norm_num) _

theorem negative_extreme : BanditRLProof.FixedRegression.signMass (-1/2) true ∈ Set.Ioc (0:ℝ) 1 :=
  sign_weight_interval _ (by norm_num) _

theorem without_mean_bound : BanditRLProof.FixedRegression.signMass 2 false < 0 := by norm_num [BanditRLProof.FixedRegression.signMass]

theorem past_tape_end (x₀ : ↥(pairChoices 3)) (θ : Fin 1 → ℝ) (ω : Fin 1 → I) :
    prefixWeight x₀ (fun _ _ _ => x₀) (pairWeight 3 θ) ω [true,false,true] ∈ Set.Ioc (0:ℝ) 1 :=
  prefix_weight_interval x₀ _ _ (pair_mean_range 3 (by decide) θ) _ _

end Tests.ActionPrefixBoundsCanary
