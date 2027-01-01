import BanditRLProof.OnlineMirrorProtocol
import BanditRLProof.OnlineMirrorUpdate

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.8 and (6.5)–(6.6), pp. 65–66. A boundary support contradicts
the right limit along the segment toward the previous prediction.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

/-- Either the inward derivatives tend to negative infinity or all feasible points are interior. -/
def mirrorInterior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X V : Set E) : Prop :=
  (∀ y ∈ frontier X, ∀ x ∈ interior X,
    Tendsto (fun a : ℝ => inner ℝ (gradient ψ ((1-a) • y + a • x)) (x-y))
      (𝓝[>] (0:ℝ)) atBot) ∨ V ⊆ interior X

/-- Geometry of Theorem 6.8 before assuming any step is attained. -/
def mirrorDomain {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X V : Set E) : Prop :=
  StrictConvexOn ℝ X ψ ∧ DifferentiableOn ℝ ψ (interior X) ∧
  V.Nonempty ∧ IsClosed V ∧ Convex ℝ V ∧ V ⊆ X ∧ mirrorInterior ψ X V

theorem support_ray {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {X V : Set E} (hs : ConvexOn ℝ X ψ)
    (hd : DifferentiableOn ℝ ψ (interior X)) (hv : Convex ℝ V) (hsub : V ⊆ X)
    {x y u : E} (hx : x ∈ V ∩ interior X) (hy : y ∈ V)
    (hu : u ∈ SourceSubdifferential (restrictedPenalty V ψ) y)
    {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    inner ℝ u (x-y) ≤ inner ℝ (gradient ψ ((1-a) • y + a • x)) (x-y) := by
  let z := (1-a) • y + a • x
  have hz : z ∈ V := hv hy hx.1 (sub_nonneg.mpr hb.le) ha.le (by ring)
  have hz' : z ∈ interior X :=
    hs.1.combo_self_interior_mem_interior (hsub hy) hx.2 (sub_nonneg.mpr hb.le) ha (by ring)
  have hd' := hd.differentiableAt (isOpen_interior.mem_nhds hz')
  have h := hu z
  rw [restricted_eq _ _ hy,restricted_eq _ _ hz,← EReal.coe_add,EReal.coe_le_coe_iff] at h
  have h' := divergence_nonneg X ψ hs y z (hsub hy) (hsub hz) hd'
  have he : z-y = a • (x-y) := by
    unfold z
    rw [sub_smul,one_smul,smul_sub]
    abel
  rw [he,real_inner_smul_right] at h
  rw [divergence_eq_gradient _ _ _ hd',← neg_sub z y,he,inner_neg_right,real_inner_smul_right] at h'
  change _ ≤ inner ℝ (gradient ψ z) (x-y)
  apply le_of_mul_le_mul_left _ ha
  linarith only [h,h']

theorem step_interior {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {X V : Set E} (h : mirrorDomain ψ X V)
    {x : E} (hx : x ∈ V ∩ interior X) {η : ℝ} (hη : 0 < η) {g y : E}
    (hy : y ∈ mirrorCandidates ψ V η g x) : y ∈ interior X := by
  obtain ⟨hs,hd,_,_,hv,hsub,hguard⟩ := h
  rcases hguard with limit | sub
  · by_contra hn
    have hb : y ∈ frontier X := ⟨subset_closure (hsub hy.1),hn⟩
    have hu := (mirror_support hx.1 (hd.differentiableAt (isOpen_interior.mem_nhds hx.2))
      hη g y).mp hy
    have he := (limit y hb x hx.2).eventually
      (eventually_lt_atBot (inner ℝ (gradient ψ x - η • g) (x-y)))
    have hi : ∀ᶠ a : ℝ in 𝓝[>] (0:ℝ), 0 < a ∧ a < 1 :=
      eventually_mem_nhdsWithin.and (eventually_nhdsWithin_of_eventually_nhds
        (gt_mem_nhds zero_lt_one))
    obtain ⟨a,⟨ha,ha'⟩,hbad⟩ := (hi.and he).exists
    exact (not_lt_of_ge (support_ray hs.convexOn hd hv hsub hx hy.1 hu ha ha')) hbad
  · exact sub hy.1
theorem stays_interior :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X V : Set E), mirrorDomain ψ X V →
    ∀ (x₀ : E), x₀ ∈ V ∩ interior X → ∀ (η : ℕ → ℝ) (g : ℕ → E) (T : ℕ),
    (∀ t < T, 0 < η t) →
    (∀ t < T, ∀ x ∈ V ∩ interior X, mirrorTrace ψ V x₀ η g t = some x →
      (mirrorCandidates ψ V (η t) (g t) x).Nonempty) →
    ∀ t ≤ T, ∃ x ∈ V ∩ interior X, mirrorTrace ψ V x₀ η g t = some x := by
  intro E inst ip fd ψ X V h x₀ hx₀ η g T hη hatt t ht
  induction t with
  | zero => exact ⟨x₀,hx₀,rfl⟩
  | succ t ih =>
    obtain ⟨x,hx,htr⟩ := ih (by omega)
    obtain ⟨hem,hmem⟩ := (mirror_protocol ψ V x₀ η g).2.2 t x htr
    have ht' : t < T := ht
    cases he : mirrorTrace ψ V x₀ η g (t+1) with
    | none => exact (hem.mp he (hatt t ht' x hx htr)).elim
    | some z =>
      have hz := hmem z he
      exact ⟨z,⟨hz.1,step_interior h hx (hη t ht') hz⟩,rfl⟩

end BanditRL.OnlineConvex
