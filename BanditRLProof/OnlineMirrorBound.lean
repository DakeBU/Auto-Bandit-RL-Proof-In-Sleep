import BanditRLProof.OnlineMirrorAttainment
import BanditRLProof.OnlineAffineGap

/-!
Orabona, arXiv 1912.13213v10, Lemma 6.10 and (6.7), p. 67. Retain all three comparisons and the chosen
norm. A supporting feedback vector is needed only at the prediction.
-/

open BanditRL.OnlineBregman BanditRL.OnlinePrescientBregman
open BanditRL.OnlineLearning.GroupNorm BanditRL.OnlineLearning.Leader
open Finset Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem mirror_variation {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {V : Set E} (hv : Convex ℝ V) {x z : E}
    (hx : DifferentiableAt ℝ ψ x) (hz : DifferentiableAt ℝ ψ z)
    {η : ℝ} (hη : 0 < η) {g : E} (hmin : z ∈ mirrorCandidates ψ V η g x)
    {u : E} (hu : u ∈ V) :
    0 ≤ inner ℝ (η • g + gradient ψ z - gradient ψ x) (u-z) ∧
    η * inner ℝ g (x-u) ≤ divergence ψ u x - divergence ψ u z -
      divergence ψ z x + inner ℝ (η • g) (x-z) := by
  have hf : ConvexOn ℝ V (fun y => inner ℝ g y) := by
    simpa only [InnerProductSpace.toDual_apply_apply] using
      (InnerProductSpace.toDual ℝ E g).toLinearMap.convexOn hv
  have hr := proximal_one_step V _ ψ η hη x z hmin.1 hf hx hz
    (by simpa only [one_div] using hmin.2) u hu
  have he := (three_point_affine ψ z x u hx).1 hz
  rw [inner_sub_left] at he
  constructor
  · rw [inner_sub_left,inner_add_left,real_inner_smul_left,inner_sub_right g]
    linarith only [he,hr]
  · rw [real_inner_smul_left,inner_sub_right,inner_sub_right]
    linarith only [hr]

theorem dual_penalty {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {p : E → ℝ} (hp : normLaw p) (g d : E) {η μ r : ℝ} (hη : 0 < η) (hm : 0 < μ)
    (hr : μ/2 * p d ^ 2 ≤ r) :
    inner ℝ (η • g) (-d) - r ≤ η^2 / (2*μ) * (dualSize p g)^2 := by
  rw [real_inner_smul_left,inner_neg_right]
  have hc := mul_le_mul_of_nonneg_left
    ((neg_le_abs (inner ℝ g d)).trans ((dual_bounds hp g).2.2 d)) hη.le
  apply le_trans (b := η * (dualSize p g * p d) - μ/2 * p d^2) (sub_le_sub hc hr)
  conv_rhs => rw [div_mul_eq_mul_div]
  rw [le_div_iff₀ (by positivity : 0 < 2*μ)]
  nlinarith only [sq_nonneg (η * dualSize p g - μ * p d)]
theorem mirror_bound :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (p ψ : E → ℝ) (X V : Set E) (μ : ℝ), mirrorModel p ψ X V μ →
    ∀ x ∈ V ∩ interior X, ∀ η : ℝ, 0 < η → ∀ (g : E) (ℓ : E → ℝ),
    g ∈ SourceSubdifferential (restrictedPenalty V ℓ) x →
    ∀ z ∈ mirrorCandidates ψ V η g x, ∀ u ∈ V,
      let Δ := divergence ψ u x - divergence ψ u z
      let R := Δ - divergence ψ z x + inner ℝ (η • g) (x-z)
      0 ≤ inner ℝ (η • g + gradient ψ z - gradient ψ x) (u-z) ∧
      η * (ℓ x - ℓ u) ≤ η * inner ℝ g (x-u) ∧
      η * inner ℝ g (x-u) ≤ R ∧
      R ≤ Δ + η^2 / (2*μ) * (dualSize p g)^2 := by
  intro E inst ip fd p ψ X V μ m x hx η hη g ℓ hg z hz u hu Δ R
  obtain ⟨h,hp,hm,_,hj⟩ := id m
  have hv := h.2.2.2.2.1
  have hd := h.2.1.differentiableAt (isOpen_interior.mem_nhds hx.2)
  have hd' := h.2.1.differentiableAt (isOpen_interior.mem_nhds (step_interior h hx hη hz))
  obtain ⟨ha,hb⟩ := mirror_variation hv hd hd' hη hz hu
  refine ⟨ha,?_,hb,?_⟩
  · apply mul_le_mul_of_nonneg_left _ hη.le
    have hh := hg u
    rw [restricted_eq _ _ hx.1,restricted_eq _ _ hu,← EReal.coe_add,EReal.coe_le_coe_iff,
      ← neg_sub x u,inner_neg_right] at hh
    linarith only [hh]
  · have hr := (strong_gap hp ψ V μ hm hv hj).2 z hz.1 x hx.1 hd
    have he := dual_penalty hp g (z-x) hη hm hr
    rw [neg_sub] at he
    unfold R
    linarith only [he]

end BanditRL.OnlineConvex
