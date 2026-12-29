import BanditRLProof.RL.CircleContinuity

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Differentiate the history likelihood and transfer the derivative to its score.
-/

open Finset
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem angular_mass_ends {m : ℕ} (A : List Bool → Fin m → ℝ) (θ : Fin m → ℝ)
    (h : List Bool) (j : Fin m) :
    angularMass A (Function.update θ j (2*Real.pi)) h =
      angularMass A (Function.update θ j 0) h := by
  induction h with
  | nil => simp [angularMass]
  | cons b h ih => rw [angularMass, angularMass, ih, circle_period_endpoints]

theorem angular_mass_derivative {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) (j : Fin m) (x : ℝ) :
    HasDerivAt (fun z => angularMass A (Function.update θ j z) h)
      (angularMass A (Function.update θ j x) h *
        angularScore A (Function.update θ j x) h j) x := by
  induction h with
  | nil =>
    simp only [angularMass, angularScore, mul_zero]
    exact hasDerivAt_const _ _
  | cons b h ih =>
    have r := weighted_chance_derivative (fun z => angularMass A (Function.update θ j z) h)
      (fun z => circleMean (A h) (Function.update θ j z)) x
      (angularScore A (Function.update θ j x) h j) _ b ih
      (circle_coordinate_derivative (A h) θ j x) (circle_mean_abs hm _ _)
    simp only [angularMass,angularScore,Function.update_self]
    exact r

theorem history_transfer {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (θ : Fin m → ℝ) (h : List Bool) (j : Fin m) :
    (∫ z in (0:ℝ)..(2*Real.pi),
      Real.cos (A h j-z)*angularMass A (Function.update θ j z) h) =
    ∫ z in (0:ℝ)..(2*Real.pi), Real.sin (A h j-z)*
      (angularMass A (Function.update θ j z) h * angularScore A (Function.update θ j z) h j) := by
  have up : Continuous (fun z : ℝ => Function.update θ j z) :=
    continuous_const.update j continuous_id
  exact angular_transfer (fun z => angularMass A (Function.update θ j z) h)
    (fun z => angularMass A (Function.update θ j z) h * angularScore A (Function.update θ j z) h j)
    (A h j) (angular_mass_derivative hm A θ h j)
    (((angular_mass_continuous A h).comp up).mul ((angular_score_continuous hm A h j).comp up))
    (angular_mass_ends A θ h j)

end BanditRLProof.RL.AngularLower
