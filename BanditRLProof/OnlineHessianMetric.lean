import BanditRLProof.OnlineLocalNorms
import BanditRLProof.OnlineGroupedNorm
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Algebra.QuadraticDiscriminant

/-!
Orabona, arXiv 1912.13213v10, Pages 64 and 77–78. Identify the two norms when the Hessian has positive
quadratic form. Symmetry follows from the derivatives at the indicated base.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.Leader
open Set Filter
open scoped Topology
open BanditRL.OnlineLearning.GroupNorm

noncomputable section

namespace BanditRL.OnlineConvex

/-- Square root of a quadratic form, a norm when the operator is symmetric positive definite. -/
def hessianSize {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E) (x : E) : ℝ := Real.sqrt (inner ℝ x (H x))

theorem hessian_symmetric {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ψ : E → ℝ} {U : Set E} (ho : IsOpen U) (hd : DifferentiableOn ℝ ψ U)
    {z : E} (hz : z ∈ U) (hg : DifferentiableAt ℝ (gradient ψ) z) (u v : E) :
    inner ℝ (fderiv ℝ (gradient ψ) z u) v = inner ℝ u (fderiv ℝ (gradient ψ) z v) := by
  let L := (InnerProductSpace.toDual ℝ E).toContinuousLinearEquiv.toContinuousLinearMap
  have hf : ∀ᶠ y in 𝓝 z, HasFDerivAt ψ ((L ∘ gradient ψ) y) y := by
    filter_upwards [ho.mem_nhds hz] with y hy
    exact (hd.differentiableAt (ho.mem_nhds hy)).hasGradientAt
  have hL := L.hasFDerivAt.comp z hg.hasFDerivAt
  rw [← real_inner_comm u]
  exact second_derivative_symmetric_of_eventually_of_real hf hL u v

theorem metric_norm {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (H : E →L[ℝ] E) (hs : ∀ u v, inner ℝ (H u) v = inner ℝ u (H v))
    (hp : ∀ u, u ≠ 0 → 0 < inner ℝ u (H u)) :
    normLaw (hessianSize H) := by
  have hn (u : E) : 0 ≤ inner ℝ u (H u) := by
    by_cases hu : u = 0
    · simp [hu]
    exact (hp u hu).le
  unfold normLaw hessianSize
  refine ⟨fun _ => Real.sqrt_nonneg _,?_,?_,?_⟩
  · intro u
    constructor
    · intro he
      by_contra hu
      exact (Real.sqrt_pos.mpr (hp u hu)).ne' he
    · rintro rfl
      simp
  · intro r x
    rw [map_smul,real_inner_smul_left,real_inner_smul_right,← mul_assoc,← sq,
      Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs]
  · intro x y
    have h : ∀ t : ℝ, 0 ≤ inner ℝ x (H x) * (t*t) +
        (2*inner ℝ x (H y))*t + inner ℝ y (H y) := by
      intro t
      have ht := hn (t • x + y)
      rw [map_add,map_smul,inner_add_left,inner_add_right,inner_add_right,
        real_inner_smul_left,real_inner_smul_left,real_inner_smul_right,real_inner_smul_right,
        real_inner_comm (H x) y,hs] at ht
      linarith only [ht]
    have hd := discrim_le_zero h
    unfold discrim at hd
    have hab : inner ℝ x (H y) ≤ Real.sqrt (inner ℝ x (H x)) * Real.sqrt (inner ℝ y (H y)) := by
      rw [← Real.sqrt_mul (hn x)]
      calc
        _ ≤ |inner ℝ x (H y)| := le_abs_self _
        _ = Real.sqrt ((inner ℝ x (H y))^2) := (Real.sqrt_sq_eq_abs _).symm
        _ ≤ _ := Real.sqrt_le_sqrt (by linarith only [hd])
    rw [map_add,inner_add_left,inner_add_right,inner_add_right,
      real_inner_comm (H x) y,hs,Real.sqrt_le_left (by positivity)]
    linarith only [hab, Real.sq_sqrt (hn x), Real.sq_sqrt (hn y)]

theorem local_metric :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (U : Set E), IsOpen U → DifferentiableOn ℝ ψ U →
    ∀ z ∈ U, DifferentiableAt ℝ (gradient ψ) z →
    let H := fderiv ℝ (gradient ψ) z
    (∀ u, u ≠ 0 → 0 < inner ℝ u (H u)) →
    (∀ u v, inner ℝ (H u) v = inner ℝ u (H v)) ∧ H.IsInvertible ∧
    normLaw (hessianSize H) ∧ normLaw (hessianSize H.inverse) ∧
    (∀ g, localCost ψ g z = (hessianSize H.inverse g)^2 / 2) := by
  intro E inst ip fd ψ U ho hd z hz hg H hp
  have hs : ∀ u v, inner ℝ (H u) v = inner ℝ u (H v) := hessian_symmetric ho hd hz hg
  have hi := invert_positive H hp
  have hs' (u v : E) : inner ℝ (H.inverse u) v = inner ℝ u (H.inverse v) := by
    have h := hs (H.inverse u) (H.inverse v)
    rw [hi.self_apply_inverse,hi.self_apply_inverse] at h
    exact h.symm
  have hp' (u : E) (hu : u ≠ 0) : 0 < inner ℝ u (H.inverse u) := by
    have hn : H.inverse u ≠ 0 := by
      intro e
      apply hu
      rw [← hi.self_apply_inverse u,e,map_zero]
    have h := hp _ hn
    rwa [hi.self_apply_inverse,real_inner_comm] at h
  refine ⟨hs,hi,metric_norm H hs hp,metric_norm H.inverse hs' hp',?_⟩
  intro g
  have hn : 0 ≤ inner ℝ g (H.inverse g) := by
    by_cases he : g = 0
    · simp [he]
    exact (hp' g he).le
  rw [hessianSize,Real.sq_sqrt hn]
  rfl

end BanditRL.OnlineConvex
