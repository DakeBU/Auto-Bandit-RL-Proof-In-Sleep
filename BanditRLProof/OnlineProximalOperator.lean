import BanditRLProof.OnlineProximalMinimum

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, Equation (7.8) and its immediate consequences.
Identify the entire argmin in (7.8), prove descent and recover the implicit update at the next point.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineLearning.Leader (distance_curvature)

noncomputable section

namespace BanditRL.OnlineConvex

def prox {E : Type*} [NormedAddCommGroup E] (f : E → EReal) (η : ℝ) (v : E) : E :=
  Classical.epsilon fun p => ∀ z, proxCost f η v p ≤ proxCost f η v z

theorem prox_spec {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) (p : E) :
    p = prox f η v ↔ ∀ z, proxCost f η v p ≤ proxCost f η v z := by
  have hex := prox_attained f hf hc hv hη v
  have h : ∀ z, proxCost f η v (prox f η v) ≤ proxCost f η v z :=
    Classical.epsilon_spec hex.exists
  exact ⟨fun hp => hp.symm ▸ h,fun hp => hex.unique hp h⟩

theorem equation_7_8 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) (v : E) :
    {p | ∀ z, f p + ((‖p-v‖^2 / 2 : ℝ) : EReal) ≤ f z + ((‖z-v‖^2 / 2 : ℝ) : EReal)} =
      {prox f 1 v} := by
  ext p
  rw [mem_setOf_eq,mem_singleton_iff,prox_spec f hf hc hv one_pos v p]
  simp only [proxCost,EReal.coe_one,one_mul]

theorem prox_descent {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) :
    prox f η v ∈ effectiveDomain f ∧ f (prox f η v) ≤ f v := by
  have hm := (prox_spec f hf hc hv hη v _).mp rfl
  obtain ⟨hp,hg⟩ := prox_growth f hf hv hη v _ hm
  refine ⟨hp,?_⟩
  by_cases h : v ∈ effectiveDomain f
  · have h' := hg v h
    rw [sub_self,norm_zero] at h'
    have hr : (f (prox f η v)).toReal ≤ (f v).toReal := by
      apply le_of_mul_le_mul_left _ hη
      linarith [sq_nonneg ‖prox f η v-v‖,sq_nonneg ‖v-prox f η v‖]
    have he := EReal.coe_le_coe_iff.mpr hr
    rwa [EReal.coe_toReal (ne_of_lt hp) (hf.1 _),EReal.coe_toReal (ne_of_lt h) (hf.1 _)] at he
  exact le_top.trans (le_of_not_gt h)

theorem prox_implicit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) (p : E) :
    p = prox f η v ↔ ∃ g ∈ SourceSubdifferential f p, p = v - η • g := by
  rw [prox_spec f hf hc hv hη,prox_optimality f hf hv hη]
  constructor
  · intro h
    exact ⟨_,h,by rw [smul_inv_smul₀ hη.ne',sub_sub_cancel]⟩
  rintro ⟨g,hg,he⟩
  rw [show v-p = η • g by rw [he,sub_sub_cancel], inv_smul_smul₀ hη.ne']
  exact hg

end BanditRL.OnlineConvex
