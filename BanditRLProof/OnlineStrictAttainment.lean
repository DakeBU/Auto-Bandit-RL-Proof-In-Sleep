import BanditRLProof.OnlineBregmanProjection
import BanditRLProof.OnlineStrongAttainment

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.31, pp. 76–77. A strictly convex closed cost with an interior minimizer
has compact sublevels. The constraint only needs to intersect the finite domain.
-/

open BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

theorem sphere_gap {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : SourceProper f) (hc : SourceClosed f)
    (hs : StrictConvexOn ℝ (effectiveDomain f) (fun y => (f y).toReal))
    {x : E} (hx : x ∈ effectiveDomain f) (hm : IsMinOn f Set.univ x) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ y ∈ Metric.sphere x 1, y ∈ effectiveDomain f →
      (f x).toReal + δ ≤ (f y).toReal := by
  by_cases hn : (Metric.sphere x 1 ∩ effectiveDomain f).Nonempty
  · obtain ⟨w,hw,hwmin,hwfin⟩ := compact_minimum f _ ((sourceClosed_iff_lowerSemicontinuous f).mp hc)
      (isCompact_sphere x 1) hn
    have hreal (y : E) (hy : y ∈ effectiveDomain f) :
        ((f y).toReal : EReal) = f y := EReal.coe_toReal (ne_of_lt hy) (hf.1 y)
    have hxmin : IsMinOn (fun y => (f y).toReal) (effectiveDomain f) x := by
      intro y hy
      apply EReal.coe_le_coe_iff.mp
      rw [hreal x hx,hreal y hy]
      exact hm (Set.mem_univ _)
    have hlt : (f x).toReal < (f w).toReal := by
      refine lt_of_le_of_ne (hxmin hwfin) ?_
      intro he
      have hw' : IsMinOn (fun y => (f y).toReal) (effectiveDomain f) w :=
        fun y hy => he.ge.trans (hxmin hy)
      have heq := hs.eq_of_isMinOn hw' hxmin hwfin hx
      simp [heq] at hw
    refine ⟨_,sub_pos.mpr hlt,?_⟩
    intro y hy hy'
    rw [add_sub_cancel]
    apply EReal.coe_le_coe_iff.mp
    rw [hreal w hwfin,hreal y hy']
    exact hwmin hy
  · exact ⟨1,one_pos,fun y hy hy' => (hn ⟨y,hy,hy'⟩).elim⟩
theorem strict_sublevel_compact {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : SourceProper f) (hc : SourceClosed f)
    (hs : StrictConvexOn ℝ (effectiveDomain f) (fun y => (f y).toReal))
    {x : E} (hx : x ∈ effectiveDomain f) (hm : IsMinOn f Set.univ x) (r : ℝ) :
    IsCompact {y | f y ≤ (r:EReal)} := by
  obtain ⟨δ,hδ,hgap⟩ := sphere_gap hf hc hs hx hm
  apply (isCompact_closedBall x (max 1 ((r-(f x).toReal)/δ))).of_isClosed_subset (hc r)
  intro y hy
  change f y ≤ (r:EReal) at hy
  have hy' : y ∈ effectiveDomain f := hy.trans_lt (EReal.coe_lt_top _)
  have hyr : (f y).toReal ≤ r := by
    apply EReal.coe_le_coe_iff.mp
    rwa [EReal.coe_toReal (ne_of_lt hy') (hf.1 y)]
  rw [Metric.mem_closedBall,dist_eq_norm]
  rcases le_or_gt ‖y-x‖ 1 with h | h
  · exact le_max_of_le_left h
  apply le_max_of_le_right
  let t := ‖y-x‖⁻¹
  have hd : 0 < ‖y-x‖ := zero_lt_one.trans h
  have ht : 0 < t := inv_pos.mpr hd
  have hu : 0 < 1-t := sub_pos.mpr (inv_lt_one_of_one_lt₀ h)
  have ht1 : t + (1-t) = 1 := by ring
  let z := t • y + (1-t) • x
  have hz : z ∈ Metric.sphere x 1 := by
    have he : z - x = t • (y-x) := by
      dsimp [z]
      rw [sub_smul,one_smul,smul_sub]
      abel
    rw [Metric.mem_sphere,dist_eq_norm,he,norm_smul,Real.norm_of_nonneg ht.le]
    exact inv_mul_cancel₀ hd.ne'
  have hg := hgap z hz (hs.1 hy' hx ht.le hu.le ht1)
  have hj := hs.convexOn.2 hy' hx ht.le hu.le ht1
  simp only [smul_eq_mul] at hj
  have hbound : δ ≤ (r-(f x).toReal)/‖y-x‖ := by
    rw [div_eq_inv_mul]
    dsimp [z,t] at hg hj
    dsimp [t] at ht
    nlinarith only [hg,hj,mul_le_mul_of_nonneg_left hyr ht.le]
  rw [le_div_iff₀ hδ,mul_comm]
  exact (le_div_iff₀ hd).mp hbound
theorem constrained_attainment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : SourceProper f) (hc : SourceClosed f)
    (hs : StrictConvexOn ℝ (effectiveDomain f) (fun y => (f y).toReal))
    {x : E} (hx : x ∈ effectiveDomain f) (hm : IsMinOn f Set.univ x)
    {V : Set E} (hv : IsClosed V) (hn : (V ∩ effectiveDomain f).Nonempty) :
    ∃ z ∈ V, IsMinOn f V z := by
  obtain ⟨y,hy,hy'⟩ := hn
  let K := {z | f z ≤ ((f y).toReal:EReal)}
  have hyK : y ∈ K := (EReal.coe_toReal (ne_of_lt hy') (hf.1 y)).ge
  have hk : IsCompact K := strict_sublevel_compact hf hc hs hx hm _
  obtain ⟨z,⟨hzK,hz⟩,hmin,_⟩ := compact_minimum f _ ((sourceClosed_iff_lowerSemicontinuous f).mp hc)
    (hk.inter_right hv) ⟨y,⟨hyK,hy⟩,hy'⟩
  refine ⟨z,hz,?_⟩
  intro w hw
  by_cases hwK : w ∈ K
  · exact hmin ⟨hwK,hw⟩
  · exact (show f z ≤ ((f y).toReal:EReal) from hzK).trans
      (le_of_not_ge (show ¬ f w ≤ ((f y).toReal:EReal) from hwK))

theorem split_minimum :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (f : E → EReal) (V : Set E),
    let X := effectiveDomain f
    let ψ := fun z => (f z).toReal
    SourceProper f → SourceClosed f → StrictConvexOn ℝ X ψ →
    DifferentiableOn ℝ ψ (interior X) → V.Nonempty → IsClosed V → Convex ℝ V →
    (V ∩ X).Nonempty → ∀ x ∈ interior X, IsMinOn f Set.univ x →
    (∃! z, z ∈ V ∧ IsMinOn f V z) ∧
      {z | z ∈ V ∧ IsMinOn f V z} = bregmanProjection ψ (V ∩ X) x := by
  intro E inst ip fd f V X ψ hf hc hs _ _ hV hv hn x hx hm
  have he {z y : E} (hz : z ∈ X) (hy : y ∈ X) : ψ z ≤ ψ y ↔ f z ≤ f y := by
    unfold ψ
    rw [← EReal.coe_le_coe_iff,EReal.coe_toReal (ne_of_lt hz) (hf.1 z),
      EReal.coe_toReal (ne_of_lt hy) (hf.1 y)]
  have hx' : x ∈ X := interior_subset hx
  have hl : IsLocalMin ψ x := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hx] with z hz
    exact (he hx' hz).mpr (hm (Set.mem_univ _))
  have hD (z : E) : divergence ψ z x = ψ z - ψ x := by
    simp [divergence,hl.fderiv_eq_zero]
  have eq : {z | z ∈ V ∧ IsMinOn f V z} = bregmanProjection ψ (V ∩ X) x := by
    ext z
    constructor
    · rintro ⟨hz,hzmin⟩
      obtain ⟨y,hy,hy'⟩ := hn
      have hz' : z ∈ X := (show f z ≤ f y from hzmin hy).trans_lt (show f y < ⊤ from hy')
      refine ⟨⟨hz,hz'⟩,?_⟩
      intro w hw
      change divergence ψ z x ≤ divergence ψ w x
      rw [hD,hD,sub_le_sub_iff_right]
      exact (he hz' hw.2).mpr (hzmin hw.1)
    · rintro ⟨⟨hz,hz'⟩,hzmin⟩
      refine ⟨hz,?_⟩
      intro w hw
      by_cases hw' : w ∈ X
      · apply (he hz' hw').mp
        have h : divergence ψ z x ≤ divergence ψ w x := hzmin ⟨hw,hw'⟩
        rwa [hD,hD,sub_le_sub_iff_right] at h
      · exact le_trans le_top (le_of_not_gt (show ¬ f w < ⊤ from hw'))
  refine ⟨?_,eq⟩
  obtain ⟨z,hz,hmz⟩ := constrained_attainment hf hc hs hx' hm hV hn
  have hstrict := (strict_divergence hs x).subset (Set.inter_subset_right (s := V)) (hv.inter hs.1)
  have hp (w) (hw : w ∈ V ∧ IsMinOn f V w) : w ∈ bregmanProjection ψ (V ∩ X) x :=
    eq ▸ (show w ∈ {z | z ∈ V ∧ IsMinOn f V z} from hw)
  refine ⟨z,⟨hz,hmz⟩,?_⟩
  intro w hw
  have h1 := hp w hw
  have h2 := hp z ⟨hz,hmz⟩
  exact hstrict.eq_of_isMinOn h1.2 h2.2 h1.1 h2.1

end BanditRL.OnlineConvex
