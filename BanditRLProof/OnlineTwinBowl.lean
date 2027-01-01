import BanditRLProof.OnlineRidgeLoss

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 60-61.
Verify the quadratic example and compute the exact increase for every positive step.
-/

open Finset

noncomputable section

namespace BanditRL.OnlineConvex

def twinBowl (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max ((z 0)^2 + (z 1 + 1)^2) ((z 0)^2 + (z 1 - 1)^2)

theorem bowl_convex : ConvexOn ℝ Set.univ twinBowl := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  have scalar (u v : ℝ) : (a*u+b*v)^2 ≤ a*u^2+b*v^2 := by
    calc
      _ ≤ (a*u+b*v)^2 + a*b*(u-v)^2 := le_add_of_nonneg_right (by positivity)
      _ = _ := by rw [show b=1-a by linarith]; ring
  have upper (z : EuclideanSpace ℝ (Fin 2)) :
      (z 0)^2 + (z 1 + 1)^2 ≤ twinBowl z := le_max_left _ _
  have lower (z : EuclideanSpace ℝ (Fin 2)) :
      (z 0)^2 + (z 1 - 1)^2 ≤ twinBowl z := le_max_right _ _
  apply max_le
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [show a*x 1 + b*y 1 + 1 = a*(x 1+1)+b*(y 1+1) by linarith]
    linarith only [scalar (x 0) (y 0),scalar (x 1+1) (y 1+1),
      mul_le_mul_of_nonneg_left (upper x) ha,mul_le_mul_of_nonneg_left (upper y) hb]
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    rw [show a*x 1 + b*y 1 - 1 = a*(x 1-1)+b*(y 1-1) by linarith]
    linarith only [scalar (x 0) (y 0),scalar (x 1-1) (y 1-1),
      mul_le_mul_of_nonneg_left (lower x) ha,mul_le_mul_of_nonneg_left (lower y) hb]

theorem bowl_support :
    !₂[(2:ℝ),2] ∈ SourceSubdifferential (fun z => (twinBowl z : EReal)) !₂[1,0] := by
  intro z
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,PiLp.inner_apply,Fin.sum_univ_two]
  have h : twinBowl !₂[1,0] = 2 := by norm_num [twinBowl]
  rw [h]
  change 2 + (inner ℝ (2:ℝ) (z 0 - 1) + inner ℝ (2:ℝ) (z 1 - 0)) ≤ twinBowl z
  have hreal (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
  simp only [hreal]
  calc
    _ ≤ (z 0)^2 + (z 1 + 1)^2 := by nlinarith [sq_nonneg (z 0-1),sq_nonneg (z 1)]
    _ ≤ twinBowl z := le_max_left _ _

theorem bowl_ray (η : ℝ) (hη : 0 ≤ η) :
    twinBowl (!₂[1,0] - η • !₂[2,2]) = 2 + 8 * η^2 := by
  change max ((1-η*2)^2+(0-η*2+1)^2) ((1-η*2)^2+(0-η*2-1)^2) = _
  rw [max_eq_right (by nlinarith : (1-η*2)^2+(0-η*2+1)^2 ≤ (1-η*2)^2+(0-η*2-1)^2)]
  ring

theorem figure_6_2 :
    ConvexOn ℝ Set.univ twinBowl ∧
    !₂[(2:ℝ),2] ∈ SourceSubdifferential (fun z => (twinBowl z : EReal)) !₂[1,0] ∧
    twinBowl 0 < twinBowl !₂[1,0] ∧
    ∀ η : ℝ, 0 < η → twinBowl !₂[1,0] < twinBowl (!₂[1,0] - η • !₂[2,2]) := by
  refine ⟨bowl_convex,bowl_support,by norm_num [twinBowl],?_⟩
  intro η h
  rw [bowl_ray η h.le,show twinBowl !₂[1,0] = 2 by norm_num [twinBowl]]
  exact lt_add_of_pos_right _ (by positivity)

end BanditRL.OnlineConvex
