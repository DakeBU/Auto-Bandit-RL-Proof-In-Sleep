import BanditRLProof.OnlineLinearLower
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Analysis.Normed.Module.RCLike.Real
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Exercise 5.2, p. 59. See Theorem 5.1, pp. 50–51.
Lift scalar histories along a continuous linear functional and preserve comparator regret.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineLearning
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

def dualPlay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (g : ℕ → E →L[ℝ] ℝ) (t : ℕ) : E :=
  A t (fun i => g i.val)

def dualScalar {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (φ : E →L[ℝ] ℝ) : LinearPolicy (E := ℝ) :=
  fun t h => φ (A t (fun i => h i • φ))

theorem dual_scalar_play {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (φ : E →L[ℝ] ℝ) (G : ℕ → ℝ) (t : ℕ) :
    linearRun (dualScalar A φ) G t = φ (dualPlay A (fun i => G i • φ) t) := by
  rfl

theorem dual_scalar_cost {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (A : (t : ℕ) → (Fin t → (E →L[ℝ] ℝ)) → E) (φ : E →L[ℝ] ℝ) (G : ℕ → ℝ) (y : E) (n : ℕ) :
    linearCost (dualScalar A φ) G (φ y) n =
      comparatorRegret (fun t x => (G t • φ) x) (dualPlay A (fun i => G i • φ)) y n := by
  unfold linearCost comparatorRegret
  apply congrArg₂ (· - ·)
  · refine Finset.sum_congr rfl fun t _ => ?_
    rw [dual_scalar_play]
    simp only [linearLoss, ContinuousLinearMap.smul_apply, smul_eq_mul,
      show ∀ x y : ℝ, inner ℝ x y = y * x from fun _ _ => rfl]
    exact mul_comm _ _
  · refine Finset.sum_congr rfl fun t _ => ?_
    simp only [linearLoss, ContinuousLinearMap.smul_apply, smul_eq_mul,
      show ∀ x y : ℝ, inner ℝ x y = y * x from fun _ _ => rfl]
    exact mul_comm _ _

theorem dual_scalar_norm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (φ : E →L[ℝ] ℝ) (hφ : ‖φ‖ = 1) (G : ℕ → ℝ) (L : ℝ)
    (n : ℕ) (hG : ∀ t < n, ‖G t‖ = L) :
    ∀ t < n, ‖G t • φ‖ = L := by
  intro t ht
  rw [norm_smul, hφ, mul_one, hG t ht]

end BanditRL.OnlineLower
