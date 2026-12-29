import BanditRLProof.OnlineBregmanProximal

/-!
Orabona, arXiv 1912.13213v10, Lemma 6.7, p. 64, after Chen and Teboulle (1993), and p. 77. Recover the
three-point identity in gradient form and cancel any affine perturbation.
-/

open BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineConvex

theorem affine_gap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] {ψ : E → ℝ} {y : E} (hy : DifferentiableAt ℝ ψ y)
    (g : E) (K : ℝ) (z : E) :
    divergence (fun u => ψ u + inner ℝ g u + K) z y = divergence ψ z y := by
  have h : HasFDerivAt (fun u => ψ u + inner ℝ g u + K)
      (fderiv ℝ ψ y + InnerProductSpace.toDual ℝ E g) y := by
    simpa only [InnerProductSpace.toDual_apply_apply,Pi.add_apply] using
      (hy.hasFDerivAt.add ((InnerProductSpace.toDual ℝ E g).hasFDerivAt (x := y))).add_const K
  rw [divergence,divergence,h.fderiv,ContinuousLinearMap.add_apply,
    InnerProductSpace.toDual_apply_apply,inner_sub_right]
  ring

theorem three_point_affine :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (ψ : E → ℝ) (x y z : E), DifferentiableAt ℝ ψ y →
    (DifferentiableAt ℝ ψ x →
      divergence ψ z x + divergence ψ x y - divergence ψ z y =
        inner ℝ (gradient ψ y - gradient ψ x) (z-x)) ∧
    ∀ (g : E) (K : ℝ),
      divergence (fun u => ψ u + inner ℝ g u + K) z y = divergence ψ z y := by
  intro E inst ip fd ψ x y z hy
  refine ⟨?_,fun g K => affine_gap hy g K z⟩
  intro hx
  rw [three_point_identity,ContinuousLinearMap.sub_apply,inner_sub_left,
    hx.hasGradientAt.fderiv_apply,hy.hasGradientAt.fderiv_apply]

end BanditRL.OnlineConvex
