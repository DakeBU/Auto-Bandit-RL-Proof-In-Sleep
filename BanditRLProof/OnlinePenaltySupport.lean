import BanditRLProof.OnlineLogisticMinimum
import BanditRLProof.OnlineStrongAttainment
import Mathlib.Analysis.Convex.Strong
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1 and Example 4.12, pp. 34 and 38.
Expand the positive quadratic exactly. Adding the linear part to any given global support preserves the support property and thus global admissibility.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem penalty_expansion {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) (x y : E) :
    μ / 2 * ‖y‖^2 = μ / 2 * ‖x‖^2 + inner ℝ (μ • x) (y-x) + μ / 2 * ‖y-x‖^2 := by
  rw [real_inner_smul_left,inner_sub_right,real_inner_self_eq_norm_sq,norm_sub_sq_real,
    real_inner_comm y x]
  ring

theorem penalty_push {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) (f : E → ℝ) (x b : E)
    (hb : b ∈ SourceSubdifferential (fun z => (f z : EReal)) x) :
    μ • x + b ∈ SourceSubdifferential (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) x := by
  intro y
  have h := hb y
  rw [← EReal.coe_add,EReal.coe_le_coe_iff] at h
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,inner_add_left,penalty_expansion μ x y]
  linarith [mul_nonneg (half_pos hm).le (sq_nonneg ‖y-x‖)]

theorem penalty_global {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℝ) (hm : 0 < μ) (f : E → ℝ) (hs : SubdifferentiableOn fullSpace (fun z => (f z : EReal))) :
    SubdifferentiableOn fullSpace (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,?_⟩
  intro x hx
  obtain ⟨b,hb⟩ := hs.2 x hx
  exact ⟨_,penalty_push μ hm f x b hb⟩

end BanditRL.OnlineTraining
