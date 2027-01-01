import BanditRLProof.OnlineMirrorUpdate
import BanditRLProof.OnlineStrictAttainment

/-!
Orabona, arXiv 1912.13213v10, Two-step update, p. 77. Given an interior minimizer of the first step on X,
project it onto V to obtain the original constrained update.
-/

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

theorem restricted_attainment {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : E → ℝ} {X V : Set E} (hs : StrictConvexOn ℝ X F)
    (hc : SourceClosed (restrictedPenalty X F)) (hn : V.Nonempty) (hsub : V ⊆ X)
    (hv : IsClosed V) {w : E} (hw : w ∈ X) (hm : IsMinOn F X w) :
    ∃ z ∈ V, IsMinOn F V z := by
  let f := restrictedPenalty X F
  have hf : SourceProper f := by
    refine ⟨?_,w,F w,restricted_eq _ _ hw⟩
    intro z
    by_cases hz : z ∈ X <;> simp [f,restrictedPenalty,extendedIndicator,hz]
  have he : effectiveDomain f = X := restricted_domain F X
  have hx : StrictConvexOn ℝ (effectiveDomain f) (fun z => (f z).toReal) := by
    rw [he]
    apply hs.congr
    intro y hy
    simp [f,restricted_eq _ _ hy]
  have hmin : IsMinOn f Set.univ w := by
    intro z _
    by_cases hz : z ∈ X
    · change restrictedPenalty X F w ≤ restrictedPenalty X F z
      rw [restricted_eq _ _ hw,restricted_eq _ _ hz,EReal.coe_le_coe_iff]
      exact hm hz
    · simp [f,restrictedPenalty,extendedIndicator,hz]
  obtain ⟨y,hy⟩ := hn
  obtain ⟨z,hz,hzm⟩ := constrained_attainment hf hc hx (he.ge hw) hmin hv
    ⟨y,hy,he.ge (hsub hy)⟩
  refine ⟨z,hz,?_⟩
  intro u hu
  have h : f z ≤ f u := hzm hu
  unfold f at h
  rwa [restricted_eq _ _ (hsub hz),restricted_eq _ _ (hsub hu),EReal.coe_le_coe_iff] at h

theorem interior_difference {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} {X : Set E} (x a : E) {w : E}
    (hw : w ∈ interior X) (hd : DifferentiableAt ℝ ψ w)
    (hm : IsMinOn (fun z => inner ℝ a z + divergence ψ z x) X w) (u : E) :
    inner ℝ a u + divergence ψ u x - (inner ℝ a w + divergence ψ w x) =
      divergence ψ u w := by
  have hl : IsLocalMin (fun z => inner ℝ a z + divergence ψ z x) w := by
    filter_upwards [mem_interior_iff_mem_nhds.mp hw] with z hz
    exact hm hz
  have hlin : HasFDerivAt (fun z : E => fderiv ℝ ψ x (z-x)) (fderiv ℝ ψ x) w := by
    simpa only [Function.comp_def,ContinuousLinearMap.comp_id] using
      (fderiv ℝ ψ x).hasFDerivAt.comp w ((hasFDerivAt_id w).sub_const x)
  have hgrad : HasFDerivAt (fun z => inner ℝ a z + divergence ψ z x)
      (InnerProductSpace.toDual ℝ E a + (fderiv ℝ ψ w - fderiv ℝ ψ x)) w := by
    simpa only [InnerProductSpace.toDual_apply_apply,divergence,Pi.sub_apply,Pi.add_apply] using
      ((InnerProductSpace.toDual ℝ E a).hasFDerivAt (x := w)).add
        ((hd.hasFDerivAt.sub_const (ψ x)).sub hlin)
  have eq := congrArg (fun L : E →L[ℝ] ℝ => L (u-w)) (hgrad.fderiv.symm.trans hl.fderiv_eq_zero)
  simp only [ContinuousLinearMap.add_apply,ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.zero_apply,InnerProductSpace.toDual_apply_apply,map_sub] at eq
  simp only [divergence,map_sub]
  linarith only [eq]
theorem two_step_update :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X V : Set E), StrictConvexOn ℝ X ψ →
    DifferentiableOn ℝ ψ (interior X) → V.Nonempty → V ⊆ X → IsClosed V → Convex ℝ V →
    ∀ x ∈ V, x ∈ interior X → ∀ η : ℝ, 0 < η → ∀ g : E,
    let F := fun z => inner ℝ (η • g) z + divergence ψ z x
    SourceClosed (restrictedPenalty X F) →
    ∀ w ∈ interior X, IsMinOn F X w →
      (∃! z, z ∈ bregmanProjection ψ V w) ∧
      {z | z ∈ V ∧ IsMinOn (fun y => inner ℝ g y + (1/η) * divergence ψ y x) V z} =
        bregmanProjection ψ V w := by
  intro E inst ip fd ψ X V hs hd hn hsub hV hv x _ _ η hη g F hc w hw hm
  have hsF : StrictConvexOn ℝ X F := by
    refine ⟨hs.1,?_⟩
    intro y hy z hz hne a b ha hb hab
    have H := (strict_divergence hs x).2 hy hz hne ha hb hab
    simp only [F,inner_add_right,real_inner_smul_right,smul_eq_mul]
    simp only [smul_eq_mul] at H
    linarith only [H]
  have hdiff (z : E) : F z - F w = divergence ψ z w :=
    interior_difference x _ hw (hd.differentiableAt (isOpen_interior.mem_nhds hw)) hm z
  have comp (z y : E) : F z ≤ F y ↔ divergence ψ z w ≤ divergence ψ y w := by
    rw [← hdiff,← hdiff,sub_le_sub_iff_right]
  obtain ⟨z,hz,hzm⟩ := restricted_attainment hsF hc hn hsub hV (interior_subset hw) hm
  refine ⟨(projection_unique ψ X V hs hd hsub hV hv w hw).2.mp
    ⟨z,hz,fun y hy => (comp z y).mp (hzm hy)⟩,?_⟩
  let L := fun y => inner ℝ g y + (1/η) * divergence ψ y x
  have scale (y : E) : F y = η * L y := by
    unfold F L
    rw [real_inner_smul_left]
    field_simp
  ext u
  have iffL (y : E) : L u ≤ L y ↔ divergence ψ u w ≤ divergence ψ y w := by
    rw [← comp,scale,scale,mul_le_mul_iff_right₀ hη]
  exact and_congr_right fun _ => ⟨fun h y hy => (iffL y).mp (h hy),
    fun h y hy => (iffL y).mpr (h hy)⟩

end BanditRL.OnlineConvex
