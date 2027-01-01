import BanditRLProof.OnlineExpConcavity

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 123–124, Remark 7.30, Definition 7.31 and Propositions 7.32–7.34.
Decrease the positive parameter and pull exponential concavity back along affine maps.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem exp_weight_power {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (z : EReal) :
    expWeight b z = expWeight a z ^ (b/a) := by
  by_cases h : z = ⊤
  · rw [h, exp_weight_top, exp_weight_top, Real.zero_rpow (div_pos hb ha).ne']
  simp only [expWeight, h, if_false]
  rw [← Real.exp_mul]
  congr 1
  field_simp

theorem exp_concave_smaller {E : Type*} [AddCommGroup E] [Module ℝ E] {a b : ℝ} {V : Set E} {f : E → EReal}
    (hf : IsExpConcaveOn V a f) (hb : 0 < b) (hba : b < a) : IsExpConcaveOn V b f := by
  refine ⟨hb,hf.2.1,hf.2.2.1,?_⟩
  intro x hx y hy u v hu hv huv
  simp only [smul_eq_mul, exp_weight_power hf.1 hb]
  have hp := div_pos hb hf.1
  have hc := Real.concaveOn_rpow hp.le ((div_le_one hf.1).mpr hba.le)
  have hx0 := exp_weight_nonneg a (f x)
  have hy0 := exp_weight_nonneg a (f y)
  have hm := hf.2.2.2 hx hy hu hv huv
  have hbase := hc.2 (show expWeight a (f x) ∈ Ici 0 from hx0)
    (show expWeight a (f y) ∈ Ici 0 from hy0) hu hv huv
  exact hbase.trans (Real.rpow_le_rpow (add_nonneg (mul_nonneg hu hx0) (mul_nonneg hv hy0)) hm hp.le)

theorem exp_concave_affine {E : Type*} {F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {a : ℝ} {V : Set F} {f : F → EReal}
    (hf : IsExpConcaveOn V a f) (g : E →ᵃ[ℝ] F) : IsExpConcaveOn (g ⁻¹' V) a (f ∘ g) := by
  exact ⟨hf.1,fun x => hf.2.1 (g x),hf.2.2.comp_affineMap g⟩

theorem exp_concave_linear_shift {E : Type*} {F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F] {a : ℝ} {V : Set F} {f : F → EReal}
    (hf : IsExpConcaveOn V a f) (A : E →ₗ[ℝ] F) (u : F) :
    IsExpConcaveOn {x | A x + u ∈ V} a (fun x => f (A x + u)) := by
  let g : E →ᵃ[ℝ] F := ⟨fun x => A x + u, A, by
    intro p v
    change A (v+p) + u = A v + (A p + u)
    rw [map_add,add_assoc]⟩
  exact exp_concave_affine hf g

end BanditRL.OnlineLearning.ExpConcavity
