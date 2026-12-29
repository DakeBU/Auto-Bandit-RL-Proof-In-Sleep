import BanditRLProof.RL.CirclePrior

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Integrate one coordinate at a time on the angular box.
-/

open Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem angular_slice {m : ℕ} (j : Fin (m+1)) (f : (Fin (m+1) → ℝ) → ℝ)
    (hf : Continuous f) :
    (∫ θ, f θ ∂angularPrior (m+1)) =
      ∫ y, (∫ z, f (j.insertNth (α := fun _ => ℝ) z y) ∂circleLaw) ∂angularPrior m := by
  letI : IsProbabilityMeasure circleLaw := circle_law_probability
  have h := (measurePreserving_piFinSuccAbove (α := fun _ => ℝ) (fun _ => circleLaw) j).symm
  have hi := h.integrable_comp_of_integrable (angular_integrable hf)
  unfold angularPrior
  rw [← h.integral_comp' f]
  exact integral_prod_symm _ hi

theorem angular_substitute {m : ℕ} (j : Fin m) (f g : (Fin m → ℝ) → ℝ)
    (hf : Continuous f) (hg : Continuous g)
    (h : ∀ θ, (∫ z in (0:ℝ)..2*Real.pi, f (Function.update θ j z)) =
        ∫ z in (0:ℝ)..2*Real.pi, g (Function.update θ j z)) :
    (∫ θ, f θ ∂angularPrior m) = ∫ θ, g θ ∂angularPrior m := by
  cases m with
  | zero => exact Fin.elim0 j
  | succ m =>
    rw [angular_slice j f hf, angular_slice j g hg]
    apply integral_congr_ae
    filter_upwards with y
    have he (z : ℝ) : Function.update (j.insertNth (α := fun _ => ℝ) 0 y) j z =
        j.insertNth (α := fun _ => ℝ) z y := by
      funext i
      revert i
      rw [j.forall_iff_succAbove]
      exact ⟨by simp, fun k => by simp⟩
    rw [circle_law_integral, circle_law_integral]
    simpa only [he] using congrArg (fun x : ℝ => (2*Real.pi)⁻¹*x)
      (h (j.insertNth (α := fun _ => ℝ) 0 y))

end BanditRLProof.RL.AngularLower
