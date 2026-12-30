import BanditRLProof.OnlineExpConcavity
import BanditRLProof.OnlineHalfSquare
import Mathlib.Analysis.Convex.Deriv

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35 (sufficiency only) and Example 7.36.
Test concavity on chords and differentiate the loss along one chord.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

def weightPath {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] (x y : E) (t : ℝ) : E :=
  x + t • (y - x)

def weightSlope {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (x y : E) (t : ℝ) : ℝ :=
  inner ℝ (gradient f (weightPath x y t)) (y - x)

def weightBend {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → ℝ) (x y : E) (t : ℝ) : ℝ :=
  inner ℝ (fderiv ℝ (gradient f) (weightPath x y t) (y - x)) (y - x)

theorem weight_path_mem {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {x y : E} (hx : x ∈ V) (hy : y ∈ V)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) : weightPath x y t ∈ V := by
  have h := hV hx hy (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
  rwa [show weightPath x y t = (1 - t) • x + t • y by unfold weightPath; module]

theorem concave_on_paths {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) (g : E → ℝ) :
    ConcaveOn ℝ V g ↔ ∀ x ∈ V, ∀ y ∈ V,
      ConcaveOn ℝ (Icc (0:ℝ) 1) (g ∘ weightPath x y) := by
  constructor
  · intro hg x hx y hy
    refine ⟨convex_Icc _ _, ?_⟩
    intro u hu v hv b c hb hc hbc
    have h := hg.2 (weight_path_mem hV hx hy hu) (weight_path_mem hV hx hy hv) hb hc hbc
    have eq : weightPath x y (b • u + c • v) =
        b • weightPath x y u + c • weightPath x y v := by
      calc
        _ = (b + c) • x + (b • u + c • v) • (y - x) := by simp [weightPath,hbc]
        _ = _ := by simp only [weightPath,smul_eq_mul]; module
    simpa only [Function.comp_apply,eq] using h
  · intro h
    refine ⟨hV,?_⟩
    intro x hx y hy b c hb hc hbc
    have H := (h x hx y hy).2 (left_mem_Icc.mpr zero_le_one)
      (right_mem_Icc.mpr zero_le_one) hb hc hbc
    have eq : weightPath x y c = b • x + c • y := by
      rw [show b = 1 - c by linarith]
      unfold weightPath
      module
    simpa [Function.comp_apply,smul_eq_mul,eq,show weightPath x y 0 = x by simp [weightPath],
      show weightPath x y 1 = y by simp [weightPath]] using H

theorem weight_slope_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x y : E} {t : ℝ}
    (hd : DifferentiableAt ℝ f (weightPath x y t)) :
    HasDerivAt (f ∘ weightPath x y) (weightSlope f x y t) t := by
  have hl : HasDerivAt (weightPath x y) (y - x) t := by
    unfold weightPath
    simpa using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have h := hd.hasFDerivAt.comp_hasDerivAt t hl
  rw [hd.hasGradientAt.fderiv_apply] at h
  exact h

theorem weight_bend_deriv {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {f : E → ℝ} {x y : E} {t : ℝ}
    (hg : DifferentiableAt ℝ (gradient f) (weightPath x y t)) :
    HasDerivAt (weightSlope f x y) (weightBend f x y t) t := by
  have hl : HasDerivAt (weightPath x y) (y - x) t := by
    unfold weightPath
    simpa using ((hasDerivAt_id' t).smul_const (y - x)).const_add x
  have h := (hg.hasFDerivAt.comp_hasDerivAt t hl).inner ℝ (hasDerivAt_const t (y - x))
  rw [inner_zero_right,zero_add] at h
  exact h

end BanditRL.OnlineLearning.ExpConcavity
