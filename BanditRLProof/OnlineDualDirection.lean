import BanditRLProof.OnlineDualSize
import BanditRLProof.OnlineSubgradientBasic

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.26, p. 73. Local proof correction only. The slope difference must have
the same order as the displacement. The reverse order fails for the half square.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

theorem corrected_direction :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ μ : ℝ, 0 < μ → ∀ (x y u v : E) (r s : ℝ),
    r + inner ℝ u (y-x) + μ/2 * p (y-x)^2 ≤ s →
    s + inner ℝ v (x-y) + μ/2 * p (x-y)^2 ≤ r →
    μ * p (x-y)^2 ≤ inner ℝ (u-v) (x-y) ∧
    p (x-y) ≤ (1/μ) * dualSize p (u-v) := by
  intro E inst ip fd p hp μ hμ x y u v r s h₁ h₂
  rw [← neg_sub x y,inner_neg_right] at h₁
  have hs : p (-(x-y)) = p (x-y) := by
    rw [← neg_one_smul ℝ (x-y),hp.2.2.1,abs_neg,abs_one,one_mul]
  rw [hs] at h₁
  have hl : μ * p (x-y)^2 ≤ inner ℝ (u-v) (x-y) := by
    rw [inner_sub_left]
    linarith
  refine ⟨hl,?_⟩
  have hd := dual_bounds hp (u-v)
  have hu := (le_abs_self _).trans (hd.2.2 (x-y))
  rcases (hp.1 (x-y)).eq_or_lt with he|hpos
  · rw [← he]
    exact mul_nonneg (by positivity) hd.2.1
  rw [one_div,inv_mul_eq_div,le_div_iff₀ hμ]
  apply le_of_mul_le_mul_right _ hpos
  linarith

theorem reversed_direction_fails :
  let f := fun x : ℝ => ((x^2 / 2 : ℝ) : EReal)
  (∀ x y : ℝ, (f x).toReal + inner ℝ x (y-x) + 1/2 * ‖y-x‖^2 ≤ (f y).toReal) ∧
  (∀ x : ℝ, x ∈ SourceSubdifferential f x) ∧
  inner ℝ ((0:ℝ)-1) ((1:ℝ)-0) < 1 * ‖(1:ℝ)-0‖^2 := by
  intro f
  have pair (x y : ℝ) : inner ℝ x y = x*y := RCLike.inner_apply' x y
  refine ⟨?_,?_,?_⟩
  · intro x y
    simp only [f,EReal.toReal_coe,pair,Real.norm_eq_abs,sq_abs]
    linarith [sq_nonneg (x-y)]
  · intro x y
    unfold f
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,pair]
    linarith [sq_nonneg (x-y)]
  · rw [pair]
    norm_num

end BanditRL.OnlineConvex
