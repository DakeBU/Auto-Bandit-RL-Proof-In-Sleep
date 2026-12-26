import BanditRLProof.OnlineHessianLower

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1, Theorem 4.3 and Theorem 4.6, pp. 34–36.
One quadratic lower plane at each point suffices for the chord inequality. Apply the segment estimate to the real projection on neighborhoods of finite points.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

theorem curvature_of_quadratic_planes {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E → ℝ} {f : E → EReal} {V : Set E} {μ : ℝ}
    (hp : normLaw p) (hf : SourceProper f) (hm : 0 ≤ μ)
    (hd : V ⊆ effectiveDomain f) (hv : Convex ℝ V)
    (hq : ∀ y ∈ V, ∃ g : E, ∀ x ∈ V,
      (f y).toReal + inner ℝ g (x-y) + μ/2 * p (x-y)^2 ≤ (f x).toReal) :
    normCurvature p f V μ := by
  apply (curvature_real_iff hp hf hm hd hv).mpr
  intro x hx y hy a ha hb
  let z := a • x + (1-a) • y
  have hb' := sub_nonneg.mpr hb.le
  obtain ⟨g,hg⟩ := hq z (hv hx hy ha.le hb' (by ring))
  have h₁ := hg x hx
  have h₂ := hg y hy
  rw [show x-z = (1-a) • (x-y) by unfold z; module,
    real_inner_smul_right,hp.2.2.1,abs_of_nonneg hb'] at h₁
  rw [show y-z = (-a) • (x-y) by unfold z; module,
    real_inner_smul_right,hp.2.2.1,abs_neg,abs_of_pos ha] at h₂
  change (f z).toReal ≤ _
  linarith only [mul_le_mul_of_nonneg_left h₁ ha.le,mul_le_mul_of_nonneg_left h₂ hb']

theorem theorem_4_3_hessian {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {p : E → ℝ} {f : E → EReal} {μ : ℝ}
    (hp : normLaw p) (hf : SourceProper f) (hv : IsConvexExtended f) (hm : 0 ≤ μ)
    (hs : ∀ x ∈ effectiveDomain f, ∀ y ∈ effectiveDomain f, ∃ U : Set E,
      IsOpen U ∧ segment ℝ y x ⊆ U ∧ U ⊆ effectiveDomain f ∧
      ContDiffOn ℝ 2 (fun z => (f z).toReal) U ∧
      ∀ a ∈ Icc (0 : ℝ) 1, μ * p (x-y)^2 ≤ inner ℝ
        (fderiv ℝ (gradient (fun z => (f z).toReal)) (y + a • (x-y)) (x-y)) (x-y)) :
    normCurvature p f (effectiveDomain f) μ := by
  refine curvature_of_quadratic_planes hp hf hm (Subset.refl _) (convex_effectiveDomain f hv) ?_
  intro y hy
  refine ⟨gradient (fun z => (f z).toReal) y,?_⟩
  intro x hx
  obtain ⟨U,ho,hseg,_,hc,hh⟩ := hs x hx y hy
  exact hessian_lower (F := fun z => (f z).toReal) (p := p)
    (μ := μ) (x := x) (y := y) ho hseg hc hh

end BanditRL.OnlineConvex
