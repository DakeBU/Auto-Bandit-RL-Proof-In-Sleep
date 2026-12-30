import BanditRLProof.OnlineSupportCut

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 60-61.
Verify the three affine pieces and locate every step that leaves the loss unchanged.
-/

open Finset

noncomputable section

namespace BanditRL.OnlineConvex

def ridgeLoss (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  max (-(z 0)) (max (z 0 - z 1) (z 0 + z 1))

theorem ridge_convex : ConvexOn ℝ Set.univ ridgeLoss := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb _
  have first (z : EuclideanSpace ℝ (Fin 2)) : -(z 0) ≤ ridgeLoss z :=
    le_max_left _ _
  have mid (z : EuclideanSpace ℝ (Fin 2)) : z 0 - z 1 ≤ ridgeLoss z :=
    (le_max_left _ _).trans (le_max_right _ _)
  have last (z : EuclideanSpace ℝ (Fin 2)) : z 0 + z 1 ≤ ridgeLoss z :=
    (le_max_right _ _).trans (le_max_right _ _)
  apply max_le
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (first x) ha, mul_le_mul_of_nonneg_left (first y) hb]
  apply max_le
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (mid x) ha, mul_le_mul_of_nonneg_left (mid y) hb]
  · simp only [PiLp.add_apply,PiLp.smul_apply,smul_eq_mul]
    linarith only [mul_le_mul_of_nonneg_left (last x) ha, mul_le_mul_of_nonneg_left (last y) hb]

theorem ridge_support :
    !₂[(1:ℝ),1] ∈ SourceSubdifferential (fun z => (ridgeLoss z : EReal)) !₂[1,0] := by
  intro z
  rw [← EReal.coe_add,EReal.coe_le_coe_iff,PiLp.inner_apply,Fin.sum_univ_two]
  have h : ridgeLoss !₂[1,0] = 1 := by norm_num [ridgeLoss]
  rw [h]
  change 1 + (inner ℝ (1:ℝ) (z 0 - 1) + inner ℝ (1:ℝ) (z 1 - 0)) ≤ ridgeLoss z
  have hreal (a b : ℝ) : inner ℝ a b = a*b := RCLike.inner_apply' a b
  simp only [hreal]
  calc
    _ = z 0 + z 1 := by ring
    _ ≤ ridgeLoss z := (le_max_right _ _).trans (le_max_right _ _)

theorem ridge_ray (η : ℝ) (hη : 0 ≤ η) :
    ridgeLoss (!₂[1,0] - η • !₂[1,1]) = max 1 (η - 1) := by
  change max (-(1 - η*1)) (max (1-η*1-(0-η*1)) (1-η*1+(0-η*1))) = _
  rw [max_eq_left (show 1-η*1+(0-η*1) ≤ 1-η*1-(0-η*1) by linarith)]
  rw [max_comm]
  congr 1 <;> ring

theorem example_6_1 :
    ConvexOn ℝ Set.univ ridgeLoss ∧
    !₂[(1:ℝ),1] ∈ SourceSubdifferential (fun z => (ridgeLoss z : EReal)) !₂[1,0] ∧
    ridgeLoss 0 < ridgeLoss !₂[1,0] ∧
    ∀ η : ℝ, ridgeLoss !₂[1,0] ≤ ridgeLoss (!₂[1,0] - η • !₂[1,1]) := by
  refine ⟨ridge_convex,ridge_support,by norm_num [ridgeLoss],?_⟩
  intro η
  have h : ridgeLoss !₂[1,0] = 1 := by norm_num [ridgeLoss]
  rw [h]
  rcases le_total 0 η with hη|_
  · rw [ridge_ray η hη]
    exact le_max_left _ _
  · apply le_trans _ (le_max_right _ _)
    apply le_trans _ (le_max_left _ _)
    change 1 ≤ 1-η*1-(0-η*1)
    linarith

end BanditRL.OnlineConvex
