import BanditRLProof.OnlineExpConcavityRules

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 123–124, Remark 7.30, Definition 7.31 and Propositions 7.32–7.34.
Prove convexity of the restricted epigraph, including infinite losses and empty domains.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem exp_weight_height_iff {a : ℝ} (ha : 0 < a) {z : EReal} (hb : z ≠ ⊥) (t : ℝ) :
    z ≤ (t : EReal) ↔ Real.exp (-a*t) ≤ expWeight a z := by
  by_cases ht : z = ⊤
  · subst z
    simp [exp_weight_top, not_le.mpr (Real.exp_pos _)]
  rw [← EReal.coe_toReal ht hb, exp_weight_real, EReal.coe_le_coe_iff, Real.exp_le_exp]
  constructor
  · intro h
    exact mul_le_mul_of_nonpos_left h (neg_nonpos.mpr ha.le)
  · intro h
    by_contra! h'
    exact (not_lt.mpr h) (mul_lt_mul_of_neg_left h' (neg_lt_zero.mpr ha))

theorem exp_concave_epigraph {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} {V : Set E} {f : E → EReal} (hf : IsExpConcaveOn V a f) :
    Convex ℝ ((V ×ˢ (Set.univ : Set ℝ)) ∩ realEpigraph f) := by
  intro x hx y hy u v hu hv huv
  refine ⟨⟨hf.2.2.1 hx.1.1 hy.1.1 hu hv huv,mem_univ _⟩,?_⟩
  change f (u • x.1 + v • y.1) ≤ ((u*x.2 + v*y.2 : ℝ) : EReal)
  apply (exp_weight_height_iff hf.1 (hf.2.1 _) _).mpr
  have h₁ := (exp_weight_height_iff hf.1 (hf.2.1 x.1) x.2).mp hx.2
  have h₂ := (exp_weight_height_iff hf.1 (hf.2.1 y.1) y.2).mp hy.2
  calc
    Real.exp (-a * (u*x.2+v*y.2)) = Real.exp (u • (-a*x.2) + v • (-a*y.2)) := by
      simp only [smul_eq_mul]
      congr 1
      ring
    _ ≤ u * Real.exp (-a*x.2) + v * Real.exp (-a*y.2) :=
      convexOn_exp.2 (mem_univ _) (mem_univ _) hu hv huv
    _ ≤ u * expWeight a (f x.1) + v * expWeight a (f y.1) :=
      add_le_add (mul_le_mul_of_nonneg_left h₁ hu) (mul_le_mul_of_nonneg_left h₂ hv)
    _ ≤ _ := hf.2.2.2 hx.1.1 hy.1.1 hu hv huv

theorem exp_concave_finite {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} {V : Set E} {f : E → EReal} (hf : IsExpConcaveOn V a f) :
    ConvexOn ℝ (V ∩ effectiveDomain f) (fun x => (f x).toReal) := by
  rw [convexOn_iff_convex_epigraph]
  have hh := exp_concave_epigraph hf
  rw [realEpigraph_toReal f hf.2.1] at hh
  convert hh using 1
  ext p
  simp [and_assoc]

theorem exp_concave_global {E : Type*} [AddCommGroup E] [Module ℝ E] {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f) :
    IsConvexExtended f := by
  simpa [IsConvexExtended] using exp_concave_epigraph hf

end BanditRL.OnlineLearning.ExpConcavity
