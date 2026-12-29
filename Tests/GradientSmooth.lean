import BanditRLProof.RL.GradientSmooth
import Mathlib.Tactic

open Finset
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineConvex

noncomputable section
namespace Tests.GradientSmoothCanary

open BanditRLProof.PolicyGradient

def peak (x : ℝ) := -(x^2)

theorem peak_smooth : gradientSmooth peak 2 := by
  apply (smooth_equiv (by norm_num : (0:ℝ) ≤ 2)).mpr
  exact negative_square.1

theorem peak_grad (x : ℝ) : gradient peak x = -(2*x) := by
  have h : HasDerivAt peak (-(2*x)) x := by
    simpa [peak] using (hasDerivAt_pow 2 x).neg
  exact h.hasGradientAt'.gradient

theorem slope_separation :
    supportValue (fun z => ‖z‖)
      (fun u => fderiv ℝ peak 1 u - fderiv ℝ peak (-2) u) = 6 := by
  rw [gradient_dual_distance, peak_grad, peak_grad, Real.norm_eq_abs]
  norm_num

theorem tight_modulus {β : ℝ} (h : gradientSmooth peak β) : 2 ≤ β := by
  have b := h.2 1 0
  norm_num [peak_grad, Real.norm_eq_abs] at b
  exact b

theorem no_lipschitz_zero : ¬ gradientSmooth peak 0 := by
  intro h
  exact (by norm_num : ¬ (2 : ℝ) ≤ 0) (tight_modulus h)

theorem constant_plane :
    smoothRelative (fun z : EuclideanSpace ℝ (Fin 2) => ‖z‖)
      (fun _ => 4) Set.univ 0 := by
  apply (smooth_equiv le_rfl).mp
  exact ⟨differentiable_const _, fun _ _ => by simp⟩

theorem null_dimension : gradientSmooth (fun _ : EuclideanSpace ℝ (Fin 0) => (5 : ℝ)) (-2) := by
  refine ⟨differentiable_const _, fun x y => ?_⟩
  rw [Subsingleton.elim x y]
  simp

end Tests.GradientSmoothCanary
