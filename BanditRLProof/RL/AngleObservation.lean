import BanditRLProof.RL.AngleSignNoise

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Compute one conditional sign observation under the finite history law.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem angular_next_ratio {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) (b : Bool) :
    angularMass A θ (b :: h) / angularMass A θ h =
      (signExperiment (circleMean (A h) θ)).real {b} := by
  rw [angularMass,sign_law_atom _ (circle_mean_abs hm _ _)]
  exact mul_div_cancel_left₀ _ (angular_mass_pos hm A θ h).ne'

theorem angular_next_mean {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) :
    (∫ b, BanditRLProof.FixedRegression.rewardSign b ∂signExperiment (circleMean (A h) θ)) = circleMean (A h) θ := by
  exact sign_law_expectation _ (circle_mean_abs hm _ _)

theorem angular_next_mgf {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) :
    ProbabilityTheory.HasSubgaussianMGF
      (fun b => BanditRLProof.FixedRegression.rewardSign b - circleMean (A h) θ) 1 (signExperiment (circleMean (A h) θ)) := by
  exact sign_law_mgf _ (circle_mean_abs hm _ _)

theorem angular_next_mixture {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) (f : Bool → ℝ) :
    (∑ b, angularMass A θ (b :: h) * f b) =
      angularMass A θ h * ∫ b, f b ∂signExperiment (circleMean (A h) θ) := by
  rw [signExperiment,BanditRLProof.Exp3.integral_finiteActionMeasure_eq_sum _ _
    (sign_law_distribution _ (circle_mean_abs hm _ _)),mul_sum]
  simp only [angularMass,mul_assoc]

end BanditRLProof.RL.AngularLower
