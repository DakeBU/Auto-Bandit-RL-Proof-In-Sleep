import BanditRLProof.RL.KernelContinuation
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelContinuationCanary

open BanditRLProof.RL.AngularLower

theorem next_first {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) :
    Measurable (Function.uncurry
      (nextValue (D := D) w false (fun s => w ⬝ᵥ (s 0).val))) := by
  apply next_measurable
  unfold dotProduct
  exact Finset.measurable_sum _ fun _ _ =>
    measurable_const.mul (measurable_subtype_coe.comp (measurable_pi_apply 0)).eval

theorem signed_test {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (s : ℕ → ↥D) (x : ↥D) : |nextValue w true (fun _ => -1) s x| ≤ 1 :=
  next_bound w hu true _ 1 (by intros;norm_num) s x

theorem mean_test {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] :
    Measurable (fun s => ∫ x, nextValue w false (fun _ => 1) s x ∂κ [true] s) :=
  next_average_measurable _ _ _ _ measurable_const

theorem zero_test {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] (s : ℕ → ↥D) :
    |∫ x, nextValue w true (fun _ => 0) s x ∂κ [] s| ≤ 0 :=
  next_average_bound (κ []) w hu true _ 0 (by intros;simp) s

end Tests.KernelContinuationCanary
