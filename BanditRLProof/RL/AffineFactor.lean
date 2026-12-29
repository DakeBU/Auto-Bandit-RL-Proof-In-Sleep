import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
The first derivative of an affine factor has the norm of its linear part. All higher derivatives vanish.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem affine_iter_first {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) (b : ℝ) (x : E) :
    ‖iteratedFDeriv ℝ 1 (fun y => b + a y) x‖ = ‖a‖ := by
  rw [norm_iteratedFDeriv_one]
  exact congrArg (fun L : E →L[ℝ] ℝ => ‖L‖) (a.hasFDerivAt.const_add b).fderiv

theorem affine_iter_higher {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) (b : ℝ) (x : E) (i : ℕ) (hi : 2 ≤ i) :
    ‖iteratedFDeriv ℝ i (fun y => b + a y) x‖ = 0 := by
  obtain ⟨j,rfl⟩ : ∃ j, i = j+1+1 := ⟨i-2,by omega⟩
  have hd : fderiv ℝ (fun y => b + a y) = fun _ => a := by
    funext y
    exact (a.hasFDerivAt.const_add b).fderiv
  rw [← norm_iteratedFDeriv_fderiv,hd,iteratedFDeriv_succ_const]
  simp

theorem affine_iter_budget {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : E →L[ℝ] ℝ) (b : ℝ) (ha : ‖a‖ ≤ 1) (x : E) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun y => b + a y) x‖ ≤ 1 := by
  cases n with
  | zero => exact (affine_iter_first a b x).le.trans ha
  | succ n => rw [affine_iter_higher a b x _ (by omega)]; exact zero_le_one

end BanditRLProof.PolicyGradient
