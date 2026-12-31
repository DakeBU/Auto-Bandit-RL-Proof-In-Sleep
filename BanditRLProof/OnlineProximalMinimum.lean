import BanditRLProof.OnlineProximalCost

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, p. 119, Equation (7.8) and its immediate consequences.
Use one relative-interior support to attain the minimum and identify its subgradient condition.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineGradientDescent
open BanditRL.OnlineLearning.Leader (distance_curvature)

noncomputable section

namespace BanditRL.OnlineConvex

theorem prox_contact {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) :
    ∃ p ∈ effectiveDomain f, ∃ g : E →L[ℝ] ℝ, ∀ z ∈ effectiveDomain f,
      proxCost f η v p + (g (z-p) : EReal) ≤ proxCost f η v z := by
  obtain ⟨hp,hd⟩ := prox_domain f hf hη v
  obtain ⟨w,s,hs⟩ := hp.2
  have hne : (effectiveDomain (proxCost f η v)).Nonempty := by
    refine ⟨w,?_⟩
    change proxCost f η v w < ⊤
    rw [hs]
    exact EReal.coe_lt_top _
  have hcv := (prox_shape f hf hv hη v).1
  obtain ⟨p,hp'⟩ := hne.intrinsicInterior (convex_effectiveDomain _ hcv)
  obtain ⟨a,b,ht,hb⟩ := affine_support_of_relative_domain_interior _ hp.1 hcv p hp'
  rw [← hd]
  refine ⟨p,intrinsicInterior_subset hp',a,?_⟩
  intro z _
  rw [← ht,← EReal.coe_add,map_sub,show a p + b + (a z - a p) = a z + b by ring]
  exact hb z

theorem prox_attained {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (f : E → EReal) (hf : SourceProper f)
    (hc : SourceClosed f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) :
    ∃! p, ∀ z, proxCost f η v p ≤ proxCost f η v z := by
  obtain ⟨hp,hd⟩ := prox_domain f hf hη v
  have hs : effectiveDomain f ⊆ effectiveDomain (proxCost f η v) := hd.ge
  have hcut (r : ℝ) : IsClosed {x | x ∈ effectiveDomain f ∧ proxCost f η v x ≤ (r:EReal)} := by
    have he : {x | x ∈ effectiveDomain f ∧ proxCost f η v x ≤ (r:EReal)} =
        {x | proxCost f η v x ≤ (r:EReal)} := by
      ext x
      exact ⟨fun h => h.2,fun h => ⟨hd.le (lt_of_le_of_lt h (EReal.coe_lt_top _)),h⟩⟩
    rw [he]
    exact prox_closed f hf hc hη v r
  obtain ⟨p,⟨hdom,hmin⟩,hu⟩ := carrier_minimum _ _ 1 hp hs one_pos
    (prox_shape f hf hv hη v).2 hcut (prox_contact f hf hv hη v)
  refine ⟨p,?_,?_⟩
  · intro z
    by_cases hz : proxCost f η v z < ⊤
    · exact hmin (hd.le hz)
    exact le_top.trans (le_of_not_gt hz)
  intro y hy
  exact hu y ⟨hd.le (lt_of_le_of_lt (hy p) (hs hdom)),fun z _ => hy z⟩

theorem prox_growth {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E)
    (p : E) (hm : ∀ z, proxCost f η v p ≤ proxCost f η v z) :
    p ∈ effectiveDomain f ∧ ∀ z ∈ effectiveDomain f,
      η * (f p).toReal + ‖p-v‖^2 / 2 + ‖z-p‖^2 / 2 ≤ η * (f z).toReal + ‖z-v‖^2 / 2 := by
  obtain ⟨hp,hd⟩ := prox_domain f hf hη v
  obtain ⟨x,s,hs⟩ := hp.2
  have hm' : p ∈ effectiveDomain f := by
    rw [← hd]
    exact lt_of_le_of_lt (hm x) (hs.symm ▸ EReal.coe_lt_top s)
  refine ⟨hm',?_⟩
  intro z hz
  have h := (prox_shape f hf hv hη v).2
  have hj := stronglyConvex_minimum_growth _ _ 1 hp h.1 hd.ge zero_le_one h.2
    p hm' (fun w _ => hm w) z hz
  rw [prox_finite f hf η v p hm',prox_finite f hf η v z hz,EReal.toReal_coe,EReal.toReal_coe] at hj
  linarith

theorem prox_optimality {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal) (hf : SourceProper f) (hv : IsConvexExtended f) {η : ℝ} (hη : 0 < η) (v : E) (p : E) :
    (∀ z, proxCost f η v p ≤ proxCost f η v z) ↔ η⁻¹ • (v-p) ∈ SourceSubdifferential f p := by
  have he (x : E) (hx : x ∈ effectiveDomain f) :
      ((f x).toReal : EReal) = f x := EReal.coe_toReal (ne_of_lt hx) (hf.1 x)
  have ident (z : E) :
      ‖z-v‖^2 = ‖z-p‖^2 + ‖p-v‖^2 - 2 * inner ℝ (v-p) (z-p) := by
    rw [show z-v = z-p-(v-p) by abel,norm_sub_sq_real, norm_sub_rev p v,
      real_inner_comm (z-p) (v-p)]
    ring
  constructor
  · intro hm z
    obtain ⟨hp,hg⟩ := prox_growth f hf hv hη v p hm
    by_cases hz : z ∈ effectiveDomain f
    · rw [← he p hp,← he z hz,← EReal.coe_add,EReal.coe_le_coe_iff,real_inner_smul_left]
      have h := hg z hz
      rw [ident z] at h
      rw [← le_sub_iff_add_le',← div_eq_inv_mul,div_le_iff₀ hη]
      linarith
    exact le_top.trans (le_of_not_gt hz)
  intro hg z
  have hp := subgradient_point_finite f hf p _ hg
  by_cases hz : z ∈ effectiveDomain f
  · have h := hg z
    rw [← he p hp,← he z hz,← EReal.coe_add,EReal.coe_le_coe_iff,real_inner_smul_left,
      ← le_sub_iff_add_le',← div_eq_inv_mul,div_le_iff₀ hη] at h
    rw [prox_finite f hf η v p hp,prox_finite f hf η v z hz,EReal.coe_le_coe_iff,ident z]
    linarith [sq_nonneg ‖z-p‖]
  have hd := (prox_domain f hf hη v).2
  exact le_top.trans (le_of_not_gt (show z ∉ effectiveDomain (proxCost f η v) by rwa [hd]))

end BanditRL.OnlineConvex
