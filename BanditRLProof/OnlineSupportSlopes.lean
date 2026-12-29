import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
import Mathlib.Topology.Order.Monotone
import Mathlib.Tactic.Linarith

/-!
Orabona, arXiv 1912.13213v10, Support inequalities for the restriction in Theorem A.1, p. 291.
Every selected slope lies between the endpoint values.
-/

open Set

noncomputable section

namespace BanditRL.OnlineConvex

theorem support_control :
  ∀ u v : ℝ → ℝ,
    (∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t) →
    MonotoneOn v (Icc 0 1) ∧
    LipschitzOnWith (Real.toNNReal (max |v 0| |v 1|)) u (Icc 0 1) := by
  intro u v h
  have hm : MonotoneOn v (Icc 0 1) := by
    intro s hs t ht hst
    rcases hst.eq_or_lt with he | he
    · rw [he]
    apply le_of_mul_le_mul_right _ (sub_pos.mpr he)
    linarith [h s hs t ht,h t ht s hs]
  refine ⟨hm,LipschitzOnWith.of_dist_le_mul ?_⟩
  let M := max |v 0| |v 1|
  have hM : 0 ≤ M := (abs_nonneg _).trans (le_max_left _ _)
  have bound (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) : |v s| ≤ M := by
    apply abs_le.mpr
    constructor
    · exact (neg_le_neg (le_max_left _ _)).trans ((neg_abs_le _).trans
        (hm (left_mem_Icc.mpr zero_le_one) hs hs.1))
    · exact (hm hs (right_mem_Icc.mpr zero_le_one) hs.2).trans
        ((le_abs_self _).trans (le_max_right _ _))
  have side (s : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) :
      u s - u t ≤ M * |s-t| := by
    calc
      _ ≤ v s * (s-t) := by linarith [h s hs t ht]
      _ ≤ |v s * (s-t)| := le_abs_self _
      _ ≤ _ := by rw [abs_mul];exact mul_le_mul_of_nonneg_right (bound s hs) (abs_nonneg _)
  intro s hs t ht
  rw [Real.dist_eq,Real.dist_eq,Real.coe_toNNReal _ hM]
  refine abs_le.mpr ⟨?_,side s hs t ht⟩
  have hts := side t ht s hs
  rw [abs_sub_comm t s] at hts
  change - (M * |s-t|) ≤ u s - u t
  linarith

theorem support_secant (u v : ℝ → ℝ)
    (h : ∀ s ∈ Icc (0:ℝ) 1, ∀ t ∈ Icc (0:ℝ) 1, u s + v s * (t-s) ≤ u t)
    (x y : ℝ) (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (hne : y ≠ x) :
    min (v x) (v y) ≤ slope u x y ∧ slope u x y ≤ max (v x) (v y) := by
  have side (s t : ℝ) (hs : s ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc (0:ℝ) 1) (hst : s < t) :
      v s ≤ slope u s t ∧ slope u s t ≤ v t := by
    rw [slope_def_field,le_div_iff₀ (sub_pos.mpr hst),div_le_iff₀ (sub_pos.mpr hst)]
    constructor <;> linarith [h s hs t ht,h t ht s hs]
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · obtain ⟨hl,hu⟩ := side y x hy hx hlt
    rw [slope_comm]
    exact ⟨(min_le_right _ _).trans hl,hu.trans (le_max_left _ _)⟩
  · obtain ⟨hl,hu⟩ := side x y hx hy hlt
    exact ⟨(min_le_left _ _).trans hl,hu.trans (le_max_right _ _)⟩

end BanditRL.OnlineConvex
