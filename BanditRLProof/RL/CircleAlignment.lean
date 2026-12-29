import BanditRLProof.RL.CircleSlices

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Use cancellation at the endpoints to express average alignment.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem averaged_coordinate {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (h : List Bool) (j : Fin m) :
    (∫ θ, Real.sin (A h j - θ j) * (angularMass A θ h * angularScore A θ h j) ∂angularPrior m) =
    ∫ θ, Real.cos (A h j - θ j) * angularMass A θ h ∂angularPrior m := by
  refine angular_substitute j _ _ ?_ ?_ ?_
  · exact Continuous.mul (by fun_prop)
      ((angular_mass_continuous _ _).mul (angular_score_continuous hm A h j))
  · exact Continuous.mul (by fun_prop) (angular_mass_continuous _ _)
  · intro θ
    simpa only [Function.update_self] using (history_transfer hm A θ h j).symm

theorem averaged_history {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ)
    (h : List Bool) :
    (∫ θ, ∑ j, Real.sin (A h j - θ j) * (angularMass A θ h * angularScore A θ h j) ∂angularPrior m) =
    ∫ θ, ∑ j, Real.cos (A h j - θ j) * angularMass A θ h ∂angularPrior m := by
  rw [integral_finset_sum,integral_finset_sum]
  · exact sum_congr rfl fun j _ => averaged_coordinate hm A h j
  · intro j _
    exact angular_integrable (Continuous.mul (by fun_prop) (angular_mass_continuous _ _))
  · intro j _
    exact angular_integrable (Continuous.mul (by fun_prop)
      ((angular_mass_continuous _ _).mul (angular_score_continuous hm A h j)))

theorem averaged_alignment {m : ℕ} (hm : 0 < m) (A : List Bool → Fin m → ℝ) (t : ℕ) :
    (∫ θ, angularMixed A θ t ∂angularPrior m) =
      (m:ℝ) - 2*m*(∫ θ, angularGap A θ t ∂angularPrior m) := by
  letI : IsProbabilityMeasure (angularPrior m) := angular_probability m
  have hu : (∫ θ, (m:ℝ) - 2*m*angularGap A θ t ∂angularPrior m) =
      (m:ℝ) - 2*m*(∫ θ, angularGap A θ t ∂angularPrior m) := by
    rw [integral_sub (integrable_const _) ((angular_integrable (gap_continuous A t)).const_mul _),
      integral_const_mul]
    simp
  rw [← hu]
  simp_rw [← angular_cosine_sum hm]
  unfold angularMixed
  rw [integral_finset_sum,integral_finset_sum]
  · exact sum_congr rfl fun h _ => averaged_history hm A h.toList
  · intro h _
    apply angular_integrable
    refine continuous_finset_sum _ fun j _ => ?_
    exact Continuous.mul (by fun_prop) (angular_mass_continuous _ _)
  · intro h _
    apply angular_integrable
    refine continuous_finset_sum _ fun j _ => ?_
    exact Continuous.mul (by fun_prop)
      ((angular_mass_continuous _ _).mul (angular_score_continuous hm A h.toList j))

end BanditRLProof.RL.AngularLower
