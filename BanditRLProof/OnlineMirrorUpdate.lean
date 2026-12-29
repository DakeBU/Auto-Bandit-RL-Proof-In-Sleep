import BanditRLProof.OnlineDualCarrier
import BanditRLProof.OnlineBregmanProximal
import BanditRLProof.OnlineLeaderPotential
import BanditRLProof.OnlineConvexOptimality

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.28 and (6.8), pp. 65 and 74–75. The step is positive.
A support for the restricted penalty recovers the update even on the boundary.
-/

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

theorem restricted_domain {E : Type*} (ψ : E → ℝ) (V : Set E) :
    effectiveDomain (restrictedPenalty V ψ) = V := by
  ext z
  by_cases hz : z ∈ V
  · exact iff_of_true ((restricted_eq V ψ hz).trans_lt (EReal.coe_lt_top _)) hz
  · simp [effectiveDomain,restrictedPenalty,extendedIndicator,hz]

theorem restriction_closed {E : Type*} [TopologicalSpace E] (ψ : E → ℝ)
    {X V : Set E} (hs : V ⊆ X) (hc : IsClosed V) (h : SourceClosed (restrictedPenalty X ψ)) :
    SourceClosed (restrictedPenalty V ψ) := by
  intro r
  have he : {z | restrictedPenalty V ψ z ≤ (r:EReal)} =
      V ∩ {z | restrictedPenalty X ψ z ≤ (r:EReal)} := by
    ext z
    by_cases hz : z ∈ V
    · simp [hz,restricted_eq _ ψ hz,restricted_eq _ ψ (hs hz)]
    · simp [restrictedPenalty,extendedIndicator,hz]
  rw [he]
  exact hc.inter (h r)

theorem restriction_geometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) {ψ : E → ℝ}
    {V : Set E} (hn : V.Nonempty) (hv : Convex ℝ V) {μ : ℝ} (hm : 0 < μ)
    (hs : ∀ x ∈ V, ∀ y ∈ V, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2) :
    let f := restrictedPenalty V ψ
    SourceProper f ∧ IsConvexExtended f ∧ quadraticSupports p f μ := by
  intro f
  obtain ⟨w,hw⟩ := hn
  have hf : SourceProper f := by
    refine ⟨?_,w,ψ w,restricted_eq _ _ hw⟩
    intro z
    by_cases hz : z ∈ V <;> simp [f,restrictedPenalty,extendedIndicator,hz]
  have hd : effectiveDomain f = V := restricted_domain ψ V
  have hj (x : E) (hx : x ∈ V) (y : E) (hy : y ∈ V) (a : ℝ) (ha : 0 < a) (hb : a < 1) :
      f (a • x + (1-a) • y) ≤ (a:EReal) * f x + ((1-a:ℝ):EReal) * f y -
        ((μ/2 * a * (1-a) * p (x-y)^2 : ℝ):EReal) := by
    have hz := hv hx hy ha.le (sub_nonneg.mpr hb.le) (by ring)
    unfold f
    rw [restricted_eq _ _ hz,restricted_eq _ _ hx,restricted_eq _ _ hy,
        ← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
    exact hs x hx y hy a ha hb
  refine ⟨hf,?_,?_⟩
  · apply (theorem_2_4 _ hf.1 (hd.symm ▸ hv)).mpr
    rw [hd]
    intro x hx y hy a ha hb
    apply (hj x hx y hy a ha hb).trans
    unfold f
    rw [restricted_eq _ _ hx,restricted_eq _ _ hy,← EReal.coe_mul,← EReal.coe_mul,
        ← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
    exact sub_le_self _ (by have : 0 < 1-a := sub_pos.mpr hb; positivity)
  · intro x u hu y
    have hx : x ∈ V := hd ▸ subgradient_point_finite f hf x u hu
    by_cases hy : y ∈ V
    · have hi := carrier_growth hp hf hm.le hv hd.ge hj hx (innerₗ E u) (fun z _ => hu z) hy
      unfold f at hi ⊢
      rw [restricted_eq _ _ hx,restricted_eq _ _ hy,EReal.toReal_coe,EReal.toReal_coe] at hi
      rw [restricted_eq _ _ hx,restricted_eq _ _ hy,← EReal.coe_add,EReal.coe_le_coe_iff,← add_assoc]
      exact hi
    · simp [f,restrictedPenalty,extendedIndicator,hy]

theorem mirror_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} {V : Set E} {x : E} (hx : x ∈ V)
    (hd : DifferentiableAt ℝ ψ x) {η : ℝ} (hη : 0 < η) (g z : E) :
    (z ∈ V ∧ IsMinOn (fun y => inner ℝ g y + (1/η) * divergence ψ y x) V z) ↔
    gradient ψ x - η • g ∈ SourceSubdifferential (restrictedPenalty V ψ) z := by
  let u := gradient ψ x - η • g
  let L := fun y => inner ℝ g y + (1/η) * divergence ψ y x
  have eq (y : E) : η * (L y - L z) = ψ y - (ψ z + inner ℝ u (y-z)) := by
    unfold L u
    rw [divergence_eq_gradient _ _ _ hd,divergence_eq_gradient _ _ _ hd,
      inner_sub_left,real_inner_smul_left]
    simp only [inner_sub_right]
    field_simp
    ring
  have compare (y : E) (hz : z ∈ V) (hy : y ∈ V) :
      L z ≤ L y ↔ restrictedPenalty V ψ z + (inner ℝ u (y-z) : EReal) ≤ restrictedPenalty V ψ y := by
    rw [restricted_eq _ _ hz,restricted_eq _ _ hy,← EReal.coe_add,EReal.coe_le_coe_iff,
      ← sub_nonneg (a := L y),← sub_nonneg (a := ψ y),← eq y]
    exact (mul_nonneg_iff_of_pos_left hη).symm
  constructor
  · rintro ⟨hz,h⟩ y
    by_cases hy : y ∈ V
    · exact (compare _ hz hy).mp (h hy)
    · simp [restrictedPenalty,extendedIndicator,hy]
  · intro h
    have hz : z ∈ V := by
      by_contra hn
      have bad := h x
      rw [restricted_eq _ _ hx] at bad
      simp [restrictedPenalty,extendedIndicator,hn] at bad
    exact ⟨hz,fun y hy => (compare _ hz hy).mpr (h y)⟩

theorem mirror_update :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (ψ : E → ℝ) (X V : Set E) (μ : ℝ),
    0 < μ → Convex ℝ X → SourceClosed (restrictedPenalty X ψ) →
    (∀ x ∈ X, ∀ y ∈ X, ∀ a : ℝ, 0 < a → a < 1 →
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y - μ/2 * a * (1-a) * p (x-y)^2) →
    V.Nonempty → V ⊆ X → IsClosed V → Convex ℝ V →
    ∀ x ∈ V, x ∈ interior X → DifferentiableAt ℝ ψ x →
    ∀ η : ℝ, 0 < η → ∀ g : E,
    let f := restrictedPenalty V ψ
    let u := gradient ψ x - η • g
    let M := {z | z ∈ V ∧ IsMinOn (fun y => inner ℝ g y + (1/η) * divergence ψ y x) V z}
    smoothConjugate p f μ ∧ (∃! z, z ∈ M) ∧
      ∀ z, z ∈ M ↔ HasGradientAt (fun v => (fenchelConjugate f v).toReal) z u := by
  intro E inst ip fd p hp ψ X V μ hm _ hcl hJ hn hsub hV hv x hx _ hd η hη g f u M
  obtain ⟨hf,hc,hq⟩ := restriction_geometry hp hn hv hm
    (fun z hz y hy => hJ z (hsub hz) y (hsub hy))
  have closed := restriction_closed ψ hsub hV hcl
  obtain ⟨w,hw,_,_⟩ := nearby_support hf closed hc (restricted_eq _ _ hx) zero_lt_one
  obtain ⟨hs,hg⟩ := dual_regularity hp f μ hf closed hc hm ⟨w,hw⟩ hq
  have contact (z : E) : z ∈ M ↔ u ∈ SourceSubdifferential f z :=
    mirror_support hx hd hη g z
  refine ⟨hs,?_,fun z => (contact z).trans (hg u z)⟩
  obtain ⟨z,hz,uniq⟩ := (tilted_maximum hp f μ hf closed hc hm ⟨w,hw⟩ hq u).2
  exact ⟨z,((contact z).trans (support_iff_tilt hf z u)).mpr hz,
    fun y hy => uniq y (((contact y).trans (support_iff_tilt hf y u)).mp hy)⟩

end BanditRL.OnlineConvex
