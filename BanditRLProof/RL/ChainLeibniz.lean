import BanditRLProof.RL.AffineProduct

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Apply the operator norm estimates to a coordinate and its complement in a finite Euclidean table.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem coordinate_iter_bound {I : Type*} [Fintype I] (i : I) :
    ‖(EuclideanSpace.proj i : EuclideanSpace ℝ I →L[ℝ] ℝ)‖ ≤ 1 := by
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one ?_
  intro x
  rw [one_mul]
  exact PiLp.norm_apply_le x i

theorem coordinate_iter_product {I : Type*} [Fintype I] (i : I)
    {U : Set (EuclideanSpace ℝ I)} (hU : IsOpen U) (x : EuclideanSpace ℝ I) (hx : x ∈ U)
    (f : EuclideanSpace ℝ I → ℝ) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun y : EuclideanSpace ℝ I => y i * f y) x‖ ≤
      |x i| * ‖iteratedFDeriv ℝ (n+1) f x‖ + ((n:ℝ)+1) * ‖iteratedFDeriv ℝ n f x‖ := by
  simpa using affine_iter_unit hU x hx _ 0 (coordinate_iter_bound i) f hf n

theorem complementary_iter_product {I : Type*} [Fintype I] (i : I)
    {U : Set (EuclideanSpace ℝ I)} (hU : IsOpen U) (x : EuclideanSpace ℝ I) (hx : x ∈ U)
    (f : EuclideanSpace ℝ I → ℝ) (hf : ContDiffOn ℝ ∞ f U) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun y : EuclideanSpace ℝ I => (1-y i) * f y) x‖ ≤
      |1-x i| * ‖iteratedFDeriv ℝ (n+1) f x‖ + ((n:ℝ)+1) * ‖iteratedFDeriv ℝ n f x‖ := by
  have h : ‖-(EuclideanSpace.proj i : EuclideanSpace ℝ I →L[ℝ] ℝ)‖ ≤ 1 := by
    rw [norm_neg]
    exact coordinate_iter_bound i
  simpa [sub_eq_add_neg] using affine_iter_unit hU x hx _ 1 h f hf n

end BanditRLProof.PolicyGradient
