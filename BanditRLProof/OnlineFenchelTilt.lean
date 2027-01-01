import BanditRLProof.OnlineDualDirection
import BanditRLProof.OnlineFenchelContact
import BanditRLProof.OnlineSubgradientInterior

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.26, p. 73. Global quadratic support makes the conjugate finite everywhere.
Interior support and contact then provide a unique maximizer for every slope.
-/

open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

/-- All global supporting vectors have a quadratic lower bound against every comparison point. -/
def quadraticSupports {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (p : E → ℝ) (f : E → EReal) (μ : ℝ) : Prop :=
  ∀ x u : E, u ∈ SourceSubdifferential f x → ∀ y : E,
    f x + ((inner ℝ u (y-x) + μ/2 * p (y-x)^2 : ℝ) : EReal) ≤ f y

theorem support_iff_tilt {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {f : E → EReal} (hf : SourceProper f) (x u : E) :
    u ∈ SourceSubdifferential f x ↔
      (inner ℝ u x : EReal) - f x = fenchelConjugate f u := by
  rw [(fenchel_contact f hf x u).2.1]
  let h := fun y => (inner ℝ u y : EReal) - f y
  change (∀ y, h y ≤ h x) ↔ h x = ⨆ z, h z
  rw [← iSup_le_iff]
  exact ⟨fun hle => le_antisymm (le_iSup h x) hle,fun he => he.ge⟩

theorem support_distance {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {p : E → ℝ} (hp : normLaw p) {f : E → EReal}
    (hf : SourceProper f) {μ : ℝ} (hm : 0 < μ) (hq : quadraticSupports p f μ)
    {x y u v : E} (hx : u ∈ SourceSubdifferential f x) (hy : v ∈ SourceSubdifferential f y) :
    p (x-y) ≤ (1/μ) * dualSize p (u-v) := by
  have fx := EReal.coe_toReal (show f x < ⊤ from subgradient_point_finite f hf x u hx).ne (hf.1 x)
  have fy := EReal.coe_toReal (show f y < ⊤ from subgradient_point_finite f hf y v hy).ne (hf.1 y)
  have h₁ := hq x u hx y
  have h₂ := hq y v hy x
  rw [← fx,← fy,← EReal.coe_add,EReal.coe_le_coe_iff,← add_assoc] at h₁ h₂
  exact (corrected_direction hp μ hm x y u v _ _ h₁ h₂).2

theorem tilted_maximum :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ}, normLaw p → ∀ (f : E → EReal) (μ : ℝ),
    SourceProper f → SourceClosed f → IsConvexExtended f → 0 < μ →
    (∃ x, (SourceSubdifferential f x).Nonempty) →
    quadraticSupports p f μ → ∀ u : E,
      (∃ a : ℝ, fenchelConjugate f u = (a : EReal)) ∧
      ∃! x : E, (inner ℝ u x : EReal) - f x = fenchelConjugate f u := by
  intro E inst ip fd p hp f μ hf hcl hv hm he hq u
  obtain ⟨z,g,hg⟩ := he
  have fz := EReal.coe_toReal (show f z < ⊤ from subgradient_point_finite f hf z g hg).ne (hf.1 z)
  have cap (v : E) : fenchelConjugate f v ≤ (((inner ℝ v z - (f z).toReal +
      dualSize p (v-g)^2 / (2*μ)) : ℝ) : EReal) := by
    apply (fenchel_cap _ _ _).mpr
    intro y
    apply le_trans _ (hq z g hg y)
    rw [← fz,EReal.toReal_coe,← EReal.coe_add,EReal.coe_le_coe_iff]
    have hd := (le_abs_self _).trans ((dual_bounds hp (v-g)).2.2 (y-z))
    rw [inner_sub_left,inner_sub_right] at hd
    have hs : dualSize p (v-g) * p (y-z) ≤
        μ/2 * p (y-z)^2 + dualSize p (v-g)^2 / (2*μ) := by
      apply le_of_mul_le_mul_left _ hm
      have heq : μ * (dualSize p (v-g)^2 / (2*μ)) = dualSize p (v-g)^2/2 := by field_simp
      rw [mul_add,heq]
      linarith [sq_nonneg (μ * p (y-z) - dualSize p (v-g))]
    linarith
  have finite (v : E) : fenchelConjugate f v < ⊤ := (cap v).trans_lt (EReal.coe_lt_top _)
  refine ⟨⟨_,(EReal.coe_toReal (finite u).ne (fenchel_ne_bot f hf u)).symm⟩,?_⟩
  have hu : u ∈ interior (effectiveDomain (fenchelConjugate f)) := by
    have heq : effectiveDomain (fenchelConjugate f) = Set.univ := Set.eq_univ_of_forall finite
    rw [heq,interior_univ]
    exact Set.mem_univ _
  obtain ⟨x,hx⟩ := subgradient_exists_of_domain_interior (fenchelConjugate f)
    ((fenchel_proper f hv).mpr hf) (fenchel_shape f).2 u hu
  have hs := (fenchel_exchange f hf hcl hv x u).mpr hx
  refine ⟨x,(support_iff_tilt hf x u).mp hs,?_⟩
  intro y hy
  have dist := support_distance hp hf hm hq ((support_iff_tilt hf y u).mpr hy) hs
  rw [sub_self,((dual_norm_law hp).2.1 _).mpr rfl,mul_zero] at dist
  exact sub_eq_zero.mp ((hp.2.1 _).mp (le_antisymm dist (hp.1 _)))

end BanditRL.OnlineConvex
