import BanditRLProof.OnlineGuessingLogarithm
import BanditRLProof.OnlineHessianCurvature

/-!
Francesco Orabona, arXiv 1912.13213v10, Algorithm 2.2, Theorem 4.7 and Problem 4.2, pp. 20, 34, 37–38, 49.
Expand the full squared distance about any base point, determine its entire subdifferential and establish modulus two on every convex set.
-/

open Set Finset BanditRL.OnlineConvex
open BanditRL.OnlineGradientDescent (project)
noncomputable section
namespace BanditRL.OnlineSubgradientPolicy

def vectorSquare {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : ℕ → E) (t : ℕ) (x : E) : EReal :=
  ((‖x-z t‖^2 : ℝ) : EReal)

theorem vector_square_plane {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z x u : E) :
    ‖u-z‖^2 = ‖x-z‖^2 + inner ℝ ((2:ℝ) • (x-z)) (u-x) + ‖u-x‖^2 := by
  have e : u-z = x-z + (u-x) := by abel
  rw [e, norm_add_sq_real, real_inner_smul_left]

theorem vector_square_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : ℕ → E) (t : ℕ) (x g : E) :
    g ∈ SourceSubdifferential (vectorSquare z t) x ↔ g = (2:ℝ) • (x-z t) := by
  constructor
  · intro hg
    let a := (2:ℝ) • (x-z t)
    let v := (1/2:ℝ) • (g-a)
    have h := hg (x+v)
    simp only [vectorSquare, ← EReal.coe_add, EReal.coe_le_coe_iff] at h
    rw [vector_square_plane (z t) x (x+v), add_sub_cancel_left] at h
    have e : inner ℝ (g-a) v ≤ ‖v‖^2 := by
      rw [inner_sub_left]
      change ‖x-z t‖^2 + inner ℝ g v ≤ ‖x-z t‖^2 + inner ℝ a v + ‖v‖^2 at h
      linarith
    have he : g-a = (2:ℝ) • v := by unfold v; module
    rw [he, real_inner_smul_left, real_inner_self_eq_norm_sq] at e
    have hv : v = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖v‖])
    rw [hv, smul_zero] at he
    exact sub_eq_zero.mp he
  · rintro rfl u
    simp only [vectorSquare, ← EReal.coe_add, EReal.coe_le_coe_iff]
    rw [vector_square_plane (z t) x u]
    exact le_add_of_nonneg_right (sq_nonneg _)

theorem vector_square_modulus {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (z : ℕ → E) (t : ℕ)
    (C : Set E) (hC : Convex ℝ C) :
    SourceProper (vectorSquare z t) ∧ curvature (vectorSquare z t) C 2 := by
  have hf : SourceProper (vectorSquare z t) := ⟨fun _ => EReal.coe_ne_bot _, 0, _, rfl⟩
  have hd : C ⊆ effectiveDomain (vectorSquare z t) := fun x _ =>
    subgradient_point_finite _ hf x _ ((vector_square_support z t x _).2 rfl)
  have b : BanditRL.OnlineLearning.GroupNorm.normLaw (fun x : E => ‖x‖) :=
    ⟨norm_nonneg,fun _ => norm_eq_zero,fun a x => norm_smul a x,norm_add_le⟩
  have e := curvature_of_quadratic_planes b hf (show (0:ℝ) ≤ 2 by norm_num) hd hC
    (fun x _ => ⟨(2:ℝ) • (x-z t), fun u _ => by
      simp only [vectorSquare, EReal.toReal_coe]
      rw [vector_square_plane (z t) x u]
      exact le_of_eq (by ring)⟩)
  exact ⟨hf, ((curvature_ambient_iff _ _ _).mp e).2.2.2⟩

end BanditRL.OnlineSubgradientPolicy
