import BanditRLProof.OnlineTaylorEndpoint
import BanditRLProof.OnlineHessianMetric
import BanditRLProof.OnlineMirrorBound

/-!
Orabona, arXiv 1912.13213v10, Lemma 6.32 and (6.9), pp. 77–78. Choose two points before any comparator.
The larger domain minimizer may lie on its boundary. A support at that endpoint suffices.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology

noncomputable section

namespace BanditRL.OnlineConvex

theorem local_charge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {U : Set E} (ho : IsOpen U) (hd : DifferentiableOn ℝ ψ U)
    (hd' : DifferentiableOn ℝ (gradient ψ) U)
    (hp : ∀ z ∈ U, ∀ d : E, d ≠ 0 → 0 < inner ℝ d (fderiv ℝ (gradient ψ) z d))
    (η : ℝ) (g : E) {x y z : E} (hz : z ∈ U)
    (he : divergence ψ y x = inner ℝ (y-x) (fderiv ℝ (gradient ψ) z (y-x)) / 2) :
    inner ℝ (η • g) (x-y) - divergence ψ y x ≤ η^2 * localCost ψ g z := by
  have hs := (local_metric ψ U ho hd z hz (hd'.differentiableAt (ho.mem_nhds hz)) (hp z hz)).1
  have h := local_square _ hs (hp z hz) (η • g) (y-x)
  rw [neg_sub,map_smul,real_inner_smul_left,real_inner_smul_left,real_inner_smul_right] at h
  rw [he,localCost,real_inner_smul_left]
  linarith only [h]

theorem mirror_gain_on {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {ψ : E → ℝ} {X : Set E} {η : ℝ} (hη : 0 < η) {g x y w : E}
    (hy : y ∈ X) (hw : w ∈ mirrorCandidates ψ X η g x) :
    inner ℝ (η • g) (x-y) - divergence ψ y x ≤
      inner ℝ (η • g) (x-w) - divergence ψ w x := by
  have h := mul_le_mul_of_nonneg_left (hw.2 hy) hη.le
  rw [mul_add,mul_add,← mul_assoc η (1/η),← mul_assoc η (1/η),
    one_div,mul_inv_cancel₀ hη.ne'] at h
  rw [real_inner_smul_left,real_inner_smul_left,inner_sub_right,inner_sub_right]
  linarith only [h]

theorem local_mirror :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (X V : Set E), IsClosed X → mirrorDomain ψ X V →
    DifferentiableOn ℝ (gradient ψ) (interior X) →
    (∀ z ∈ interior X, ∀ d : E, d ≠ 0 → 0 < inner ℝ d (fderiv ℝ (gradient ψ) z d)) →
    ∀ x ∈ V ∩ interior X, ∀ η : ℝ, 0 < η → ∀ g : E,
    ∀ y ∈ mirrorCandidates ψ V η g x, ∀ w ∈ mirrorCandidates ψ X η g x,
    ∃ z ∈ openSegment ℝ x y, ∃ z' ∈ openSegment ℝ x w,
      z ∈ interior X ∧ z' ∈ interior X ∧
      ∀ u ∈ V,
        let Δ := divergence ψ u x - divergence ψ u y
        η * inner ℝ g (x-u) ≤ Δ - divergence ψ y x + inner ℝ (η • g) (x-y) ∧
        η * inner ℝ g (x-u) ≤ Δ + η^2 * min (localCost ψ g z) (localCost ψ g z') := by
  intro E inst ip fd ψ X V _ m hd' hp x hx η hη g y hy w hw
  have hX := m.1.convexOn
  have hd := m.2.1
  have hv := m.2.2.2.2.1
  have hsub := m.2.2.2.2.2.1
  have dx := hd.differentiableAt (isOpen_interior.mem_nhds hx.2)
  have hi := step_interior m hx hη hy
  have dy := hd.differentiableAt (isOpen_interior.mem_nhds hi)
  obtain ⟨z,hz,hzi,he⟩ :=
    open_remainder ψ (interior X) isOpen_interior hX.1.interior hd hd' x hx.2 y hi
  have hsup := (mirror_support (hsub hx.1) dx hη g w).mp hw
  obtain ⟨z',hz',hzi',he'⟩ := endpoint_remainder ψ X hX hd hd' x hx.2 w hw.1 ⟨_,hsup⟩
  have ha := local_charge isOpen_interior hd hd' hp η g hzi he
  have hb := (mirror_gain_on hη (hsub hy.1) hw).trans
    (local_charge isOpen_interior hd hd' hp η g hzi' he')
  refine ⟨z,hz,z',hz',hzi,hzi',?_⟩
  intro u hu Δ
  have h := (mirror_variation hv dx dy hη hy hu).2
  refine ⟨h,?_⟩
  change η * inner ℝ g (x-u) ≤ Δ - divergence ψ y x + inner ℝ (η • g) (x-y) at h
  rcases le_total (localCost ψ g z) (localCost ψ g z') with hle | hle
  · rw [min_eq_left hle]
    linarith only [h,ha]
  · rw [min_eq_right hle]
    linarith only [h,hb]

end BanditRL.OnlineConvex
