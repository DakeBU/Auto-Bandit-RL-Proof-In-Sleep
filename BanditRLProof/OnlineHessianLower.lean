import BanditRLProof.OnlineNormCurvature

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1, Theorem 4.3 and Theorem 4.6, pp. 34–36.
Second part of Theorem 4.3. Apply the segment remainder to a twice continuously differentiable real function. Test only the direction joining the two points.
-/

open BanditRL.OnlineBregman BanditRL.OnlineLearning.GroupNorm
open Set
noncomputable section
namespace BanditRL.OnlineConvex

theorem gradient_on_open {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F : E → ℝ} {U : Set E} (ho : IsOpen U) (hc : ContDiffOn ℝ 2 F U) :
    DifferentiableOn ℝ (gradient F) U := by
  have hc' : ContDiffOn ℝ 1 (fderiv ℝ F) U :=
    hc.fderiv_of_isOpen ho (by norm_num)
  exact (InnerProductSpace.toDual ℝ E).symm.toContinuousLinearEquiv.differentiable.comp_differentiableOn
    (hc'.differentiableOn one_ne_zero)

theorem hessian_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E]
    {F p : E → ℝ} {μ : ℝ} {x y : E} {U : Set E}
    (ho : IsOpen U) (hs : segment ℝ y x ⊆ U) (hc : ContDiffOn ℝ 2 F U)
    (hh : ∀ a ∈ Icc (0 : ℝ) 1, μ * p (x-y)^2 ≤
      inner ℝ (fderiv ℝ (gradient F) (y + a • (x-y)) (x-y)) (x-y)) :
    F y + inner ℝ (gradient F y) (x-y) + μ/2 * p (x-y)^2 ≤ F x := by
  have hd := hc.differentiableOn (by norm_num)
  have hy := hs (left_mem_segment ℝ y x)
  have hx := hs (right_mem_segment ℝ y x)
  have ht : ContinuousAt F (y + (1:ℝ) • (x-y)) := by
    rw [one_smul,add_sub_cancel]
    exact (hd.differentiableAt (ho.mem_nhds hx)).continuousAt
  have he : ContinuousAt (fun t : ℝ => y + t • (x-y)) 1 := by fun_prop
  obtain ⟨z,hz,_,hr⟩ := segment_remainder_on ho hd (gradient_on_open ho hc) hy
    ((openSegment_subset_segment ℝ y x).trans hs)
    (ContinuousAt.comp (f := fun t : ℝ => y + t • (x-y)) (x := 1) ht he).continuousWithinAt
  rw [divergence_eq_gradient F x y (hd.differentiableAt (ho.mem_nhds hy)),
    real_inner_comm _ (x-y)] at hr
  have hz' := openSegment_subset_segment ℝ y x hz
  rw [segment_eq_image'] at hz'
  obtain ⟨a,ha,rfl⟩ := hz'
  dsimp only at hr
  linarith only [hr,hh a ha]

end BanditRL.OnlineConvex
