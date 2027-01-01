import BanditRLProof.OnlineMirrorUpdate
import BanditRLProof.OnlineMirrorLeader

/-!
Orabona, arXiv 1912.13213v10, Example 6.29, p. 76. Compute the finite conjugate of half the squared norm
restricted to the Euclidean unit ball and identify the projected update.
-/

open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

theorem clipped_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] (u z : E) :
    u ∈ SourceSubdifferential
      (restrictedPenalty {y : E | ‖y‖ ≤ 1} (fun y => ‖y‖^2 / 2)) z ↔ z = radialClip u := by
  let V := {y : E | ‖y‖ ≤ 1}
  let ψ := fun y : E => ‖y‖^2/2
  let f := restrictedPenalty V ψ
  have he : (BanditRL.OnlineKTRate.ball E).carrier = V := Set.ext fun x => ball_mem x
  rw [← ball_projection,← nearest_iff,he]
  have comp (y : E) (hz : z ∈ V) (hy : y ∈ V) :
      f z + (inner ℝ u (y-z) : EReal) ≤ f y ↔ ‖u-z‖ ≤ ‖u-y‖ := by
    unfold f ψ
    rw [restricted_eq _ _ hz,restricted_eq _ _ hy,← EReal.coe_add,EReal.coe_le_coe_iff,
      ← sq_le_sq₀ (norm_nonneg (u-z)) (norm_nonneg (u-y)),norm_sub_sq_real,norm_sub_sq_real,
      inner_sub_right]
    constructor <;> intro h <;> linarith
  change u ∈ SourceSubdifferential f z ↔ _
  constructor
  · intro h
    have hz : z ∈ V := by
      by_contra hn
      have bad := h 0
      rw [show f 0 = (ψ 0 : EReal) from restricted_eq V ψ (by simp [V])] at bad
      simp [f,restrictedPenalty,extendedIndicator,hn,ψ] at bad
    exact ⟨hz,fun y hy => (comp y hz hy).mp (h y)⟩
  · rintro ⟨hz,h⟩ y
    by_cases hy : y ∈ V
    · exact (comp y hz hy).mpr (h y hy)
    · simp [f,restrictedPenalty,extendedIndicator,hy]

theorem ball_conjugate :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E],
    let ψ := fun z : E => ‖z‖^2 / 2
    let V := {z : E | ‖z‖ ≤ 1}
    let f := restrictedPenalty V ψ
    ∀ u : E,
      HasGradientAt ψ u u ∧
      fenchelConjugate f u =
        ((if ‖u‖ ≤ 1 then ‖u‖^2 / 2 else ‖u‖-1/2 : ℝ) : EReal) ∧
      HasGradientAt (fun v => (fenchelConjugate f v).toReal) (radialClip u) u ∧
      radialClip u = (if ‖u‖ ≤ 1 then u else ‖u‖⁻¹ • u) ∧
      radialClip u ∈ V ∧ (∀ z ∈ V, ‖u-radialClip u‖ ≤ ‖u-z‖) ∧
      ∀ x ∈ V, ∀ η : ℝ, 0 < η →
        {z | z ∈ V ∧ IsMinOn (fun y => inner ℝ u y + (1/η) * divergence ψ y x) V z} =
          {radialClip (x-η • u)} := by
  intro E inst ip fd ψ V f u
  have hp : normLaw (fun y : E => ‖y‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a y => norm_smul a y,norm_add_le⟩
  have he : (BanditRL.OnlineKTRate.ball E).carrier = V := Set.ext fun x => ball_mem x
  have near := (nearest_iff (BanditRL.OnlineKTRate.ball E) u (radialClip u)).mpr
    (ball_projection _).symm
  rw [he] at near
  have hv : Convex ℝ V := he ▸ (BanditRL.OnlineKTRate.ball E).convex
  have hc : IsClosed V := he ▸ (BanditRL.OnlineKTRate.ball E).closed
  have hclosed : SourceClosed f := by
    apply restriction_closed ψ (Set.subset_univ V) hc
    intro r
    have eq : {x | restrictedPenalty Set.univ ψ x ≤ (r : EReal)} = {x | ψ x ≤ r} := by
      ext x
      rw [Set.mem_setOf_eq,restricted_eq _ _ (Set.mem_univ x),EReal.coe_le_coe_iff]
      rfl
    rw [eq]
    exact isClosed_le (by unfold ψ; fun_prop) continuous_const
  have hJ (x : E) (_ : x ∈ V) (y : E) (_ : y ∈ V) (a : ℝ) (ha : 0 < a) (hb : a < 1) :
      ψ (a • x + (1-a) • y) ≤ a * ψ x + (1-a) * ψ y -
        1/2 * a * (1-a) * ‖x-y‖^2 := by
    unfold ψ
    rw [norm_add_sq_real,norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,
      abs_of_nonneg ha.le,abs_of_nonneg (sub_nonneg.mpr hb.le),real_inner_smul_left,
      real_inner_smul_right,norm_sub_sq_real]
    exact le_of_eq (by ring)
  obtain ⟨hf,hconv,hq⟩ := restriction_geometry hp ⟨_,near.1⟩ hv zero_lt_one hJ
  have hs : u ∈ SourceSubdifferential f (radialClip u) := (clipped_support u _).mpr rfl
  have grad := (dual_regularity hp f 1 hf hclosed hconv zero_lt_one ⟨_,u,hs⟩ hq).2
  refine ⟨half_gradient u,?_,(grad u _).mp hs,?_,near.1,near.2,?_⟩
  · rw [← (support_iff_tilt hf _ _).mp hs,restricted_eq V ψ near.1,← EReal.coe_sub,EReal.coe_eq_coe_iff]
    unfold ψ
    split_ifs with hu
    · rw [clip_inside u hu,real_inner_self_eq_norm_sq]
      ring
    · obtain ⟨hn,hd⟩ := clip_outside u (lt_of_not_ge hu)
      have hs' := norm_sub_sq_real u (radialClip u)
      rw [hn,hd] at hs'
      rw [hn]
      linarith
  · split_ifs with h
    · exact clip_inside _ h
    · rw [radialClip,min_eq_right (inv_le_one_of_one_le₀ (le_of_not_ge h))]
  · intro x hx η hη
    ext z
    rw [Set.mem_setOf_eq,Set.mem_singleton_iff,mirror_support hx (half_gradient x).differentiableAt hη,
      (half_gradient x).gradient]
    exact clipped_support _ _

end BanditRL.OnlineConvex
