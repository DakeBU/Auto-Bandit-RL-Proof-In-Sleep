import BanditRLProof.RL.ChainLeibniz
import Tests.AffineFactor
import Tests.AffineProduct
import Mathlib.Tactic

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace Tests.ChainLeibnizCanary

open BanditRLProof.PolicyGradient Tests.AffineFactorCanary Tests.AffineProductCanary

abbrev Table := EuclideanSpace ℝ (Fin 6 × Fin 3)

theorem coordinate_last : ‖(EuclideanSpace.proj (5,2) : Table →L[ℝ] ℝ)‖ ≤ 1 :=
  coordinate_iter_bound _

theorem coordinate_origin (f : Table → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖iteratedFDeriv ℝ 1 (fun y : Table => y (2,0)*f y) 0‖ ≤ |f 0| := by
  simpa using coordinate_iter_product (2,0) isOpen_univ 0 (Set.mem_univ _) f hf.contDiffOn 0

theorem coordinate_complement (f : Table → ℝ) (hf : ContDiff ℝ ∞ f) :
    ‖iteratedFDeriv ℝ 1 (fun y : Table => (1-y (2,0))*f y) 0‖ ≤
      ‖fderiv ℝ f 0‖ + |f 0| := by
  simpa using complementary_iter_product (2,0) isOpen_univ 0 (Set.mem_univ _) f hf.contDiffOn 0

theorem complement_at_one (f : Table → ℝ) (hf : ContDiff ℝ ∞ f) (x : Table) (hx : x (5,0) = 1) :
    ‖iteratedFDeriv ℝ 2 (fun y : Table => (1-y (5,0))*f y) x‖ ≤ 2*‖fderiv ℝ f x‖ := by
  have he := complementary_iter_product (5,0) isOpen_univ x (Set.mem_univ _) f hf.contDiffOn 1
  norm_num [hx] at he
  exact he

theorem higher_coordinate (x : Table) :
    ‖iteratedFDeriv ℝ 7 (fun y : Table => y (0,1)) x‖ ≤ 1 := by
  have he := affine_iter_budget (EuclideanSpace.proj (0,1) : Table →L[ℝ] ℝ) 0
    (coordinate_iter_bound _) x 6
  simp only [zero_add] at he
  exact he

end Tests.ChainLeibnizCanary
