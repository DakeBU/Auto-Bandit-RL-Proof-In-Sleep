import BanditRLProof.RL.AffineProduct
import Tests.AffineFactor
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.AffineProductCanary

open BanditRLProof.PolicyGradient Tests.AffineFactorCanary

theorem product_at_origin (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖iteratedFDeriv ℝ 1 (fun y : ℝ => y*f y) 0‖ ≤ |f 0| := by
  simpa using affine_iter_unit isOpen_univ 0 (Set.mem_univ _)
    (ContinuousLinearMap.id ℝ ℝ) 0 ContinuousLinearMap.norm_id_le f hf.contDiffOn 0

theorem second_at_origin (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖iteratedFDeriv ℝ 2 (fun y : ℝ => y*f y) 0‖ ≤ 2*‖fderiv ℝ f 0‖ := by
  have he := affine_iter_unit isOpen_univ 0 (Set.mem_univ _)
    (ContinuousLinearMap.id ℝ ℝ) 0 ContinuousLinearMap.norm_id_le f hf.contDiffOn 1
  norm_num at he
  exact he

theorem product_local (f : ℝ → ℝ) (hf : ContDiffOn ℝ ∞ f (Set.Ioo (-1) 1)) :
    ‖iteratedFDeriv ℝ 3 (fun y : ℝ => y*f y) 0‖ ≤ 3*‖iteratedFDeriv ℝ 2 f 0‖ := by
  have he := affine_iter_unit isOpen_Ioo 0 (by norm_num)
    (ContinuousLinearMap.id ℝ ℝ) 0 ContinuousLinearMap.norm_id_le f hf 2
  norm_num at he
  exact he

theorem zero_slope (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (x : ℝ) (n : ℕ) :
    ‖iteratedFDeriv ℝ (n+1) (fun y => -(2*f y)) x‖ ≤ 2*‖iteratedFDeriv ℝ (n+1) f x‖ := by
  have he := affine_iter_product isOpen_univ x (Set.mem_univ _)
    (0 : ℝ →L[ℝ] ℝ) (-2) f hf.contDiffOn n
  norm_num at he
  exact he

end Tests.AffineProductCanary
