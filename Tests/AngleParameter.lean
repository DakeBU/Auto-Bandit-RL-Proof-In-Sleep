import BanditRLProof.RL.AngleParameter
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleParameterCanary

open BanditRLProof.RL.AngularLower

theorem empty_prior : IsProbabilityMeasure (pairPrior 0) := pair_prior_probability _

theorem prior_one : pairPrior 1 Set.univ = 1 :=
  (pair_prior_probability _).measure_univ

theorem compact_parameters : IsCompact (Set.range (pairWeight 5)) :=
  pair_parameter_compact 5

theorem parameter_zero_last :
    ∀ᵐ w ∂pairPrior 3, w (pairSlots 3 (.inr 0)) = 0 := by
  filter_upwards [pair_prior_range 3] with w hw
  obtain ⟨θ,rfl⟩ := hw
  rw [pairWeight,Pi.smul_apply,pair_unused,smul_zero]

theorem average_first :
    (∫ w, w 0 ∂pairPrior 2) = ∫ θ, pairWeight 2 θ 0 ∂angularPrior 1 :=
  pair_prior_integral 2 _ (measurable_pi_apply _)

theorem integrable_first :
    Integrable (fun w => w 0) (pairPrior 2) := by
  apply (pair_prior_integrable 2 _ (measurable_pi_apply _)).2
  exact angular_integrable ((continuous_apply _).comp (pair_weight_continuous 2))

end Tests.AngleParameterCanary
