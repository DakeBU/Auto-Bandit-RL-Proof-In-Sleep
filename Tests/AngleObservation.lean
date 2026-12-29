import BanditRLProof.RL.AngleObservation
import Tests.AngleSignLaw
import Tests.AngleSignNoise
import Mathlib.Tactic

open Finset MeasureTheory
noncomputable section
namespace Tests.AngleObservationCanary

open BanditRLProof.RL.AngularLower Tests.AngleSignLawCanary Tests.AngleSignNoiseCanary

theorem first_sign (θ : Fin 1 → ℝ) :
    angularMass (fun _ => θ) θ [true] = 3/4 := by
  have h := angular_next_ratio (m:=1) (by decide) (fun _ => θ) θ [] true
  rw [circle_aligned (by decide),sign_law_atom _ (by norm_num)] at h
  have e : angularMass (fun _ => θ) θ [] = 1 := rfl
  rw [e,div_one] at h
  rw [h]
  norm_num [BanditRLProof.FixedRegression.signMass]

theorem next_mean (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) :
    (∫ b, BanditRLProof.FixedRegression.rewardSign b ∂signExperiment (circleMean (A [false,true]) θ)) =
      circleMean (A [false,true]) θ :=
  angular_next_mean (by decide) A θ _

theorem next_noise (A : List Bool → Fin 1 → ℝ) (θ : Fin 1 → ℝ) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun b => BanditRLProof.FixedRegression.rewardSign b - circleMean (A [false]) θ)
      1 (signExperiment (circleMean (A [false]) θ)) :=
  angular_next_mgf (by decide) A θ _

theorem conditional_sum (A : List Bool → Fin 2 → ℝ) (θ : Fin 2 → ℝ) (h : List Bool) :
    (∑ b, angularMass A θ (b::h) * BanditRLProof.FixedRegression.rewardSign b) =
      angularMass A θ h * circleMean (A h) θ := by
  rw [angular_next_mixture (by decide),angular_next_mean (by decide)]

end Tests.AngleObservationCanary
