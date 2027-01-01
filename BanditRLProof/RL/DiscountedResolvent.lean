import Mathlib.LinearAlgebra.Matrix.Stochastic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Group.Constructions
import Mathlib.Tactic.Linarith

/-!
# Resolvents for finite discounted chains

The vector norm is the supremum norm. This is the algebra used in
Agarwal, Brantley, Jiang, Kakade and Sun (27 June 2026), Corollary 1.5.
The Bellman equation for expected returns requires a separate argument.
-/
open Matrix
namespace BanditRLProof.DiscountedRL

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Matrix ι ι ℝ} {γ : ℝ}

/-- Row averaging is nonexpansive in the sup norm. -/
theorem norm_mulVec_le_of_rowStochastic (hP : P ∈ rowStochastic ℝ ι) (x : ι → ℝ) :
    ‖P *ᵥ x‖ ≤ ‖x‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg x)).2
  intro i
  change ‖∑ j, P i j * x j‖ ≤ ‖x‖
  calc
    _ ≤ ∑ j, ‖P i j * x j‖ := norm_sum_le _ _
    _ ≤ ∑ j, P i j * ‖x‖ := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      have hij : 0 ≤ P i j := nonneg_of_mem_rowStochastic hP
      rw [norm_mul, Real.norm_of_nonneg hij]
      exact mul_le_mul_of_nonneg_left (norm_le_pi_norm x j) hij
    _ = ‖x‖ := by rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hP i, one_mul]

/-- The residual controls the size of a vector when the discount is below one. -/
theorem discounted_residual_lower (hP : P ∈ rowStochastic ℝ ι) (hγ : 0 ≤ γ) (x : ι → ℝ) :
    (1 - γ) * ‖x‖ ≤ ‖(1 - γ • P) *ᵥ x‖ := by
  rw [sub_mulVec, one_mulVec, smul_mulVec, sub_mul, one_mul]
  refine le_trans ?_ (norm_sub_norm_le _ _)
  rw [norm_smul, Real.norm_of_nonneg hγ]
  exact sub_le_sub_left (mul_le_mul_of_nonneg_left (norm_mulVec_le_of_rowStochastic hP x) hγ) _

/-- A strictly discounted stochastic matrix has invertible Bellman residual. -/
theorem isUnit_discounted_residual (hP : P ∈ rowStochastic ℝ ι) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    IsUnit (1 - γ • P) := by
  apply mulVec_injective_iff_isUnit.mp
  intro x y heq
  have h := discounted_residual_lower hP hγ (x - y)
  rw [mulVec_sub, heq, sub_self, norm_zero] at h
  by_contra hxy
  exact (not_lt_of_ge h) (mul_pos (sub_pos.mpr hlt) (norm_pos_iff.mpr (sub_ne_zero.mpr hxy)))

/-- The linear fixed point has the resolvent formula, in both directions. -/
theorem fixedPoint_iff_resolvent (hP : P ∈ rowStochastic ℝ ι) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r q : ι → ℝ) : q = r + γ • (P *ᵥ q) ↔ q = (1 - γ • P)⁻¹ *ᵥ r := by
  have h := (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_discounted_residual hP hγ hlt)
  have eq : q = r + γ • (P *ᵥ q) ↔ (1 - γ • P) *ᵥ q = r := by
    rw [sub_mulVec, one_mulVec, smul_mulVec, sub_eq_iff_eq_add]
  rw [eq]
  constructor
  · intro e
    rw [← e, mulVec_mulVec, nonsing_inv_mul _ h, one_mulVec]
  · intro e
    rw [e, mulVec_mulVec, mul_nonsing_inv _ h, one_mulVec]

end BanditRLProof.DiscountedRL
