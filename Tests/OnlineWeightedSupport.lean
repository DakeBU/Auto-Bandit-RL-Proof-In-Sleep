import BanditRLProof.OnlineWeightedSupport
import BanditRLProof.OnlineGuessingOGD
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace Tests.OnlineWeightedSupportCanary

open BanditRL.OnlineTraining

def field01 := BanditRL.OnlineGradientDescent.unitInterval
def cost (x : ℝ) (_i : Fin 2) : ℝ := x^2

theorem square_global (i : Fin 2) :
    SubdifferentiableOn fullSpace (fun x => (cost x i : EReal)) := by
  refine ⟨⟨fun _ => EReal.coe_ne_bot _,0,_,rfl⟩,?_⟩
  intro x _
  refine ⟨2*x,?_⟩
  intro y
  have h (z w : ℝ) : inner ℝ z w = z*w := RCLike.inner_apply' _ _
  simp only [cost,← EReal.coe_add,EReal.coe_le_coe_iff,h]
  nlinarith [sq_nonneg (x-y)]

theorem square_curved (i : Fin 2) :
    curvature (fun x => (cost x i : EReal)) field01.carrier 2 := by
  refine ⟨field01.convex,?_⟩
  intro x hx z hz a ha hb
  simp only [cost,smul_eq_mul,Real.norm_eq_abs,sq_abs,← EReal.coe_mul,
    ← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
  exact le_of_eq (by ring)

theorem cross_interval (i : Fin 2) (x : ℝ) (hx : x ∈ field01.carrier) (g : ℝ)
    (hg : g ∈ SourceSubdifferential (fun z => (cost z i : EReal)) x) : ‖g‖ ≤ 3 := by
  have h : SourceLipschitzOn (fun z => (cost z i : EReal)) (Set.Ioo (-(1/2):ℝ) (3/2)) 3 := by
    refine ⟨fun _ _ => ⟨_,rfl⟩,?_⟩
    intro y hy z hz
    have hh : |y+z| ≤ (3:ℝ) := by
      rw [abs_le]
      constructor <;> linarith [hy.1,hy.2,hz.1,hz.2]
    norm_num only [cost,EReal.toReal_coe,Real.norm_eq_abs,NNReal.coe_ofNat]
    rw [sq_sub_sq,abs_mul]
    exact mul_le_mul_of_nonneg_right hh (abs_nonneg _)
  have hs : field01.carrier ⊆ Set.Ioo (-(1/2):ℝ) (3/2) := by
    intro y hy
    change y ∈ Set.Icc (0:ℝ) 1 at hy
    constructor <;> linarith [hy.1,hy.2]
  simpa using support_open field01 _ 3 ⟨_,isOpen_Ioo,hs,h⟩ x hx g hg

theorem times_three :
    curvature (fun x => ((3*cost x 0 : ℝ) : EReal)) field01.carrier 6 := by
  convert curvature_scale field01 (fun x => cost x 0) 2 (square_curved 0) 3 (by norm_num) using 1
  norm_num

theorem triple_admissible :
    SubdifferentiableOn field01 (fun x => ((3*cost x 0 : ℝ) : EReal)) :=
  feasible_rescale field01 _ (square_global 0) 3 (by norm_num)

theorem norm_nine (g : ℝ)
    (hg : g ∈ SourceSubdifferential (fun v => ((3*cost v 0 : ℝ) : EReal)) 1) :
    ‖g‖ ≤ 9 := by
  have h := scaled_support field01 _ (square_global 0) 3 (by norm_num)
    1 ⟨by norm_num,le_rfl⟩ 3 (cross_interval 0) g hg
  norm_num at h
  exact h

def origin : Domain (E := ℝ) :=
  ⟨{0},Set.singleton_nonempty _,isClosed_singleton,convex_singleton _⟩

theorem singleton_scale :
    curvature (fun x => ((2*cost x 1 : ℝ) : EReal)) origin.carrier (2*7) := by
  refine curvature_scale origin (fun x => cost x 1) 7 ?_ 2 (by norm_num)
  refine ⟨origin.convex,?_⟩
  intro x hx y hy a ha hb
  change x = (0:ℝ) at hx
  change y = (0:ℝ) at hy
  simp [hx,hy,cost]

end Tests.OnlineWeightedSupportCanary
