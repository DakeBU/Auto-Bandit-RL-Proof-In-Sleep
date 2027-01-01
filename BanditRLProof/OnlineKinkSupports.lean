import BanditRLProof.OnlineKinkCurvature

/-!
Francesco Orabona, arXiv 1912.13213v10, Examples 4.4–4.5 and Figure 4.1, pp. 36–37.
Figure 4.1. Characterize all slopes giving quadratic lower functions at zero, recover the full subdifferential, and verify both pictured lower bounds.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

theorem kink_lower_iff (g : ℝ) :
    (∀ z : ℝ, z^2 + g*z ≤ |z| + z^2) ↔ g ∈ Icc (-1 : ℝ) 1 := by
  rw [← abs_subgradient_zero]
  have he (z : ℝ) : inner ℝ g (z - 0) = g*z := by
    rw [sub_zero]
    exact RCLike.inner_apply' _ _
  constructor
  · intro h z
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,he,abs_zero,zero_add]
    linarith only [h z]
  · intro h z
    have hl := h z
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,he,abs_zero,zero_add] at hl
    linarith only [hl]

theorem kink_slopes :
    SourceSubdifferential (fun z : ℝ => ((|z| + z^2 : ℝ) : EReal)) 0 = Icc (-1 : ℝ) 1 := by
  ext g
  have he (z : ℝ) : inner ℝ g (z - 0) = g*z := by
    rw [sub_zero]
    exact RCLike.inner_apply' _ _
  rw [← kink_lower_iff]
  constructor
  · intro h z
    obtain ⟨_,hf,hm,hd,hv,hs⟩ := example_4_5
    have hl := stronglyConvex_support_growth _ _ _ hf hv hd hm hs 0 (mem_univ _)
      (innerSL ℝ g) (fun y _ => h y) z (mem_univ _)
    simp only [innerSL_apply_apply,EReal.toReal_coe,abs_zero,sub_zero,Real.norm_eq_abs,
      sq_abs] at hl
    rw [show inner ℝ g z = g*z from RCLike.inner_apply' _ _] at hl
    linarith only [hl]
  · intro h z
    rw [← EReal.coe_add,EReal.coe_le_coe_iff,he]
    simp only [abs_zero]
    linarith only [h z,sq_nonneg z]

theorem figure_4_1 :
    (∀ z : ℝ, z^2 ≤ |z| + z^2 ∧ z^2 + z/2 ≤ |z| + z^2) ∧
    (fun z : ℝ => z^2) ≠ (fun z => z^2 + z/2) := by
  constructor
  · intro z
    have h₁ := (kink_lower_iff 0).mpr (by norm_num) z
    have h₂ := (kink_lower_iff (1/2)).mpr (by norm_num) z
    constructor <;> linarith
  · intro h
    have hx := congrFun h 1
    norm_num at hx

end BanditRL.OnlineConvex
