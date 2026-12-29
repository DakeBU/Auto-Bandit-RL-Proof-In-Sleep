import BanditRLProof.OnlineLipschitzSubgradient
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, p. 90.
Control the linearization error and the size of every charge using one support vector.
-/

open Finset BanditRL.OnlineConvex
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineEnsemble

theorem ensemble_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} {x g : E} (hf : ∀ z, ∃ a : ℝ, f z = (a : EReal))
    (hg : g ∈ SourceSubdifferential f x) (u : E) :
    (f x).toReal - (f u).toReal ≤ inner ℝ g (x - u) := by
  obtain ⟨a, ha⟩ := hf x
  obtain ⟨b, hb⟩ := hf u
  have h := hg u
  rw [ha, hb, ← EReal.coe_add, EReal.coe_le_coe_iff, inner_sub_right] at h
  rw [ha, hb, EReal.toReal_coe, EReal.toReal_coe, inner_sub_right]
  linarith

theorem ensemble_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x g : E} {L : ℝ≥0} (hl : SourceLipschitzOn f Set.univ L)
    (hg : g ∈ SourceSubdifferential f x) : ‖g‖ ≤ (L : ℝ) := by
  apply subgradient_norm_le_lipschitz_ball f x 1 zero_lt_one L ?_ ?_ g hg
  · exact fun y _ => hl.1 y (Set.mem_univ y)
  · apply LipschitzOnWith.of_dist_le_mul
    intro y _ z _
    simpa only [Real.dist_eq, dist_eq_norm] using hl.2 y (Set.mem_univ y) z (Set.mem_univ z)

theorem ensemble_price {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → EReal} {x g : E} {L : ℝ≥0} (hl : SourceLipschitzOn f Set.univ L)
    (hg : g ∈ SourceSubdifferential f x) {y : E} {D : ℝ} (hy : ‖y‖ ≤ D) :
    |inner ℝ g y| ≤ (L : ℝ) * D := by
  exact (abs_real_inner_le_norm g y).trans
    (mul_le_mul (ensemble_norm hl hg) hy (norm_nonneg _) L.coe_nonneg)

theorem ensemble_linear {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {T : ℕ} (f : ℕ → E → EReal) (x g : ℕ → E) (u : E)
    (hf : ∀ t < T, ∀ z, ∃ a : ℝ, f t z = (a : EReal))
    (hg : ∀ t < T, g t ∈ SourceSubdifferential (f t) (x t)) :
    (∑ t ∈ range T, ((f t (x t)).toReal - (f t u).toReal)) ≤
      ∑ t ∈ range T, inner ℝ (g t) (x t - u) := by
  exact sum_le_sum fun t ht =>
    ensemble_gap (hf t (mem_range.mp ht)) (hg t (mem_range.mp ht)) u

end BanditRL.OnlineEnsemble
