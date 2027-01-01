import BanditRLProof.OnlineExpConstant

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 125–126 and 139, Example 7.37, Proposition 7.38, Remark 7.40 and Problem 7.7.
Give a finite nonconstant loss on the real line with an affine exponential score on the nonnegative ray.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

def rayLogLoss (x : ℝ) : ℝ :=
  if 0 ≤ x then -Real.log (1 + x) else 0

theorem ray_log_value {x : ℝ} (hx : 0 ≤ x) : rayLogLoss x = -Real.log (1 + x) := by
  exact if_pos hx

theorem ray_log_weight {x : ℝ} (hx : 0 ≤ x) :
    expWeight 1 (rayLogLoss x : EReal) = 1 + x := by
  rw [exp_weight_real,ray_log_value hx,neg_mul,one_mul,neg_neg,Real.exp_log (by linarith)]

theorem ray_log_exp_concave : IsExpConcaveOn (Ici (0 : ℝ)) 1
    (fun x : ℝ => ((rayLogLoss x : ℝ) : EReal)) := by
  refine ⟨zero_lt_one,fun _ => EReal.coe_ne_bot _,convex_Ici _,?_⟩
  intro x hx y hy b c hb hc hbc
  have h : 0 ≤ b • x + c • y := (convex_Ici (0:ℝ)) hx hy hb hc hbc
  simp only [ray_log_weight hx,ray_log_weight hy,ray_log_weight h]
  simp only [smul_eq_mul]
  linarith

theorem ray_log_example :
    ∃ (V : Set ℝ) (f : ℝ → ℝ), Convex ℝ V ∧ V ⊂ Set.univ ∧ ¬ BddAbove V ∧
      (∃ x ∈ V, ∃ y ∈ V, f x ≠ f y) ∧
      IsExpConcaveOn V 1 (fun x => (f x : EReal)) := by
  refine ⟨Ici 0,rayLogLoss,convex_Ici _,?_,?_,?_,ray_log_exp_concave⟩
  · exact ⟨subset_univ _,fun h => (by norm_num : ¬ (0:ℝ) ≤ -1) (h (mem_univ (-1)))⟩
  · exact not_bddAbove_Ici (0:ℝ)
  · refine ⟨0,mem_Ici.mpr le_rfl,1,mem_Ici.mpr zero_le_one,?_⟩
    intro h
    have H := congrArg (fun t : ℝ => expWeight 1 (t : EReal)) h
    simp only [ray_log_weight (le_refl (0:ℝ)),ray_log_weight (zero_le_one : (0:ℝ) ≤ 1)] at H
    norm_num at H

end BanditRL.OnlineLearning.ExpConcavity
