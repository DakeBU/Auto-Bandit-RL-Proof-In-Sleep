import BanditRLProof.OnlineDualRecovery
import BanditRLProof.OnlineStrongConvexSupport
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Analysis.Convex.Continuous

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.26 with the carrier condition from Definition 4.1, pp. 34 and 73–74.
Projection onto the epigraph provides supported points without increasing the cost.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

/-- Definition 4.1 on the domain of subgradients, including the convexity of that domain. -/
def supportCurvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (μ : ℝ) : Prop :=
  let V := {x | (SourceSubdifferential f x).Nonempty}
  Convex ℝ V ∧ ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
    f (a • x + (1-a) • y) ≤ (a : EReal) * f x + ((1-a : ℝ) : EReal) * f y -
      ((μ/2 * a * (1-a) * p (x-y)^2 : ℝ) : EReal)

theorem nearby_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {f : E → EReal} (hf : SourceProper f) (hcl : SourceClosed f)
    (hv : IsConvexExtended f) {y : E} {r : ℝ} (hy : f y = (r : EReal))
    {ε : ℝ} (he : 0 < ε) :
    ∃ z : E, (SourceSubdifferential f z).Nonempty ∧ dist z y ≤ ε ∧ f z ≤ f y := by
  let L := WithLp.prodContinuousLinearEquiv 2 ℝ E ℝ
  let K := L ⁻¹' realEpigraph f
  have hc : Convex ℝ K := (show Convex ℝ (realEpigraph f) from hv).linear_preimage
    L.toLinearEquiv.toLinearMap
  have hclosed : IsClosed K := by
    have hcont : Continuous (fun p : E × ℝ => (p.1, (p.2 : EReal))) :=
      continuous_fst.prodMk (continuous_coe_real_ereal.comp continuous_snd)
    exact (((sourceClosed_iff_lowerSemicontinuous f).mp hcl).isClosed_epigraph.preimage
      hcont).preimage L.continuous
  have hn : K.Nonempty := ⟨WithLp.toLp 2 (y,r),hy.le⟩
  let a := r-ε
  let q := WithLp.toLp 2 (y,a)
  obtain ⟨w,hw,hmin⟩ := exists_norm_eq_iInf_of_complete_convex hn hclosed.isComplete hc q
  let z := w.ofLp.1
  let b := w.ofLp.2
  change f z ≤ (b : EReal) at hw
  have normal (x : E) (s : ℝ) (hs : f x ≤ (s : EReal)) :
      inner ℝ (y-z) (x-z) + (a-b)*(s-b) ≤ 0 := by
    have h := (norm_eq_iInf_iff_real_inner_le_zero hc hw).mp hmin (WithLp.toLp 2 (x,s)) hs
    rw [WithLp.prod_inner_apply] at h
    change inner ℝ (y-z) (x-z) + inner ℝ (a-b) (s-b) ≤ 0 at h
    have pair : inner ℝ (a-b) (s-b) = (a-b)*(s-b) := RCLike.inner_apply' _ _
    rwa [pair] at h
  have c := normal y r hy.le
  rw [real_inner_self_eq_norm_sq] at c
  have ha : a < r := sub_lt_self _ he
  have lo : a < b := by
    by_contra! hh
    have hz : y = z := by
      apply sub_eq_zero.mp
      apply norm_eq_zero.mp
      nlinarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr (hh.trans ha.le))]
    have hr := EReal.coe_le_coe_iff.mp (hy.ge.trans (hz.symm ▸ hw : f y ≤ (b:EReal)))
    linarith
  have hi : b ≤ r := by nlinarith [sq_nonneg ‖y-z‖]
  refine ⟨z,⟨(b-a)⁻¹ • (y-z),?_⟩,?_,hw.trans ((EReal.coe_le_coe_iff.mpr hi).trans hy.ge)⟩
  · intro x
    by_cases ht : f x = ⊤
    · rw [ht]
      exact le_top
    let s := (f x).toReal
    have hs : (s : EReal) = f x := EReal.coe_toReal ht (hf.1 x)
    apply le_trans (add_le_add_left hw _)
    rw [← hs,← EReal.coe_add,EReal.coe_le_coe_iff,real_inner_smul_left,inv_mul_eq_div,
      ← le_sub_iff_add_le',div_le_iff₀ (sub_pos.mpr lo)]
    linarith [normal x s hs.ge]
  · rw [dist_comm,dist_eq_norm]
    have hε : r-a = ε := by unfold a; ring
    nlinarith [sq_nonneg (b-a),sq_nonneg (r-b),sq_nonneg ‖y-z‖,
      show ε^2 = (r-a)^2 by rw [hε]]

theorem carrier_growth {E : Type*} [AddCommGroup E] [Module ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) {f : E → EReal} (hf : SourceProper f)
    {μ : ℝ} (hm : 0 ≤ μ) {V : Set E} (hc : Convex ℝ V) (hd : V ⊆ effectiveDomain f)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      f (a • x + (1-a) • y) ≤ (a:EReal) * f x + ((1-a : ℝ) : EReal) * f y -
        ((μ/2 * a * (1-a) * p (x-y)^2 : ℝ) : EReal))
    {x : E} (hx : x ∈ V) (l : E →ₗ[ℝ] ℝ) (lbs : ∀ z ∈ V, f x + (l (z-x) : EReal) ≤ f z)
    {y : E} (hy : y ∈ V) :
    (f x).toReal + l (y-x) + μ/2 * p (y-x)^2 ≤ (f y).toReal := by
  letI : Norm E := ⟨p⟩
  let c : NormedSpace.Core ℝ E := ⟨⟨hp.1,hp.2.2.1,hp.2.2.2⟩,hp.2.1⟩
  letI := NormedAddCommGroup.ofCore c
  letI := NormedSpace.ofCore c
  exact stronglyConvex_support_growth f V μ hf hc hd hm hs x hx l.toContinuousLinearMap lbs y hy

theorem extend_supports {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) {f : E → EReal}
    (hf : SourceProper f) (hcl : SourceClosed f) (hv : IsConvexExtended f)
    {μ : ℝ} (hm : 0 ≤ μ) (h : supportCurvature p f μ) : quadraticSupports p f μ := by
  intro x u hu y
  by_cases hy : f y = ⊤
  · rw [hy]
    exact le_top
  let V := {z | (SourceSubdifferential f z).Nonempty}
  have hd : V ⊆ effectiveDomain f := by
    rintro z ⟨v,hv'⟩
    exact subgradient_point_finite f hf z v hv'
  have hx : x ∈ V := ⟨u,hu⟩
  have fx := EReal.coe_toReal (show f x < ⊤ from hd hx).ne (hf.1 x)
  have fy := EReal.coe_toReal hy (hf.1 y)
  rw [← fx,← fy,← EReal.coe_add,EReal.coe_le_coe_iff,← add_assoc]
  let G := fun z => (f x).toReal + inner ℝ u (z-x) + μ/2 * p (z-x)^2
  have cp : Continuous p := continuousOn_univ.mp ((normLaw_convex hp).continuousOn isOpen_univ)
  have cg : Continuous G := by unfold G; fun_prop
  by_contra! hlt
  obtain ⟨δ,hδ,ball⟩ := Metric.isOpen_iff.mp (isOpen_lt (continuous_const (y := (f y).toReal)) cg) y hlt
  obtain ⟨z,hz,hdist,hle⟩ := nearby_support hf hcl hv fy.symm (half_pos hδ)
  have hlow : (f y).toReal < G z := ball (Metric.mem_ball.mpr (hdist.trans_lt (half_lt_self hδ)))
  have hi := carrier_growth hp hf hm h.1 hd h.2 hx (innerₗ E u) (fun w _ => hu w) hz
  have freal := EReal.coe_toReal (show f z < ⊤ from hd hz).ne (hf.1 z)
  rw [← freal,← fy,EReal.coe_le_coe_iff] at hle
  exact hlow.not_ge (hi.trans hle)

theorem curvature_from_supports {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {p : E → ℝ} (hp : normLaw p) {f : E → EReal} (hf : SourceProper f)
    {μ : ℝ} (hc : Convex ℝ {x | (SourceSubdifferential f x).Nonempty})
    (hq : quadraticSupports p f μ) : supportCurvature p f μ := by
  refine ⟨hc,?_⟩
  intro x hx y hy a ha ha'
  let z := a • x + (1-a) • y
  have hb := sub_nonneg.mpr ha'.le
  have hz : (SourceSubdifferential f z).Nonempty := hc hx hy ha.le hb (by ring)
  have coeff (w : E) (hw : (SourceSubdifferential f w).Nonempty) :
      ((f w).toReal : EReal) = f w := by
    obtain ⟨u,hu⟩ := hw
    exact EReal.coe_toReal (show f w < ⊤ from subgradient_point_finite f hf w u hu).ne (hf.1 w)
  have ez := coeff z hz
  have ex := coeff x hx
  have ey := coeff y hy
  obtain ⟨u,hu⟩ := hz
  have left := hq z u hu x
  have right := hq z u hu y
  rw [← ex,← ez,← EReal.coe_add,EReal.coe_le_coe_iff,
    show x-z = (1-a) • (x-y) by unfold z; module,
    real_inner_smul_right,hp.2.2.1,abs_of_nonneg hb] at left
  rw [← ey,← ez,← EReal.coe_add,EReal.coe_le_coe_iff,
    show y-z = (-a) • (x-y) by unfold z; module,
    real_inner_smul_right,hp.2.2.1,abs_neg,abs_of_nonneg ha.le] at right
  change f z ≤ _
  rw [← ez,← ex,← ey,← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,
      EReal.coe_le_coe_iff]
  linarith only [mul_le_mul_of_nonneg_left left ha.le,mul_le_mul_of_nonneg_left right hb]

theorem curvature_duality :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (f : E → EReal) (μ : ℝ),
    SourceProper f → SourceClosed f → IsConvexExtended f → 0 < μ →
    (∃ x, (SourceSubdifferential f x).Nonempty) →
    (supportCurvature p f μ ↔
      Convex ℝ {x | (SourceSubdifferential f x).Nonempty} ∧ smoothConjugate p f μ) := by
  intro E inst ip fd p hp f μ hf hcl hv hm he
  constructor
  · intro hc
    exact ⟨hc.1,(dual_regularity hp f μ hf hcl hv hm he
      (extend_supports hp hf hcl hv hm.le hc)).1⟩
  · rintro ⟨hc,hs⟩
    exact curvature_from_supports hp hf hc (recover_quadratic hp f μ hf hcl hv hm he hs)

end BanditRL.OnlineConvex
