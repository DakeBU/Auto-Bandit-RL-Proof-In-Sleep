import BanditRLProof.RL.AffineFactor

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Use the iterated product estimate on an open set. Only two terms contribute when one factor is affine.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem affine_iter_product {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (a : E →L[ℝ] ℝ) (b : ℝ) (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun y => (b+a y) * f y) x‖ ≤
      |b+a x| * ‖iteratedFDeriv ℝ (n+1) f x‖ +
        ((n:ℝ)+1) * ‖a‖ * ‖iteratedFDeriv ℝ n f x‖ := by
  have hg : ContDiffOn ℝ ∞ (fun y => b+a y) U := (contDiff_const.add a.contDiff).contDiffOn
  have he := norm_iteratedFDerivWithin_mul_le hg hf hU.uniqueDiffOn hx (n:=n+1)
    (by exact_mod_cast WithTop.coe_le_coe.mpr (le_top (a := ((n+1:ℕ) : ℕ∞))))
  simp_rw [iteratedFDerivWithin_of_isOpen _ hU hx] at he
  apply he.trans
  rw [Finset.sum_range_succ',Finset.sum_range_succ']
  rw [Finset.sum_eq_zero (fun i _ => by
    rw [affine_iter_higher a b x _ (by omega),mul_zero,zero_mul])]
  rw [affine_iter_first,norm_iteratedFDeriv_zero]
  simp [Real.norm_eq_abs,add_comm]
  exact le_rfl

theorem affine_iter_unit {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {U : Set E} (hU : IsOpen U) (x : E) (hx : x ∈ U)
    (a : E →L[ℝ] ℝ) (b : ℝ) (ha : ‖a‖ ≤ 1)
    (f : E → ℝ) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun y => (b+a y) * f y) x‖ ≤
      |b+a x| * ‖iteratedFDeriv ℝ (n+1) f x‖ +
        ((n:ℝ)+1) * ‖iteratedFDeriv ℝ n f x‖ := by
  refine (affine_iter_product hU x hx a b f hf n).trans (add_le_add le_rfl ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) ha) (norm_nonneg _)

end BanditRLProof.PolicyGradient
