import BanditRLProof.OnlineMarginScore

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 125–126 and 139, Example 7.37, Proposition 7.38, Remark 7.40 and Problem 7.7.
Pull the scalar bound back to a half-space and verify the parameter for the logistic loss on a ball.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem exp_concave_subset {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {V W : Set E} {f : E → EReal}
    (hf : IsExpConcaveOn V a f) (hw : Convex ℝ W) (hs : W ⊆ V) :
    IsExpConcaveOn W a f := by
  exact ⟨hf.1,hf.2.1,hf.2.2.subset hs hw⟩

theorem margin_halfspace {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a U : ℝ} (ha : 0 < a) (hb : a ≤ Real.exp (-U)) (z : E) :
    IsExpConcaveOn {x : E | -inner ℝ z x ≤ U} a
      (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) := by
  let F (t : ℝ) : EReal := (Real.log (1 + Real.exp t) : ℝ)
  have hf : IsExpConcaveOn (Iic U) a F := by
    refine ⟨ha,fun _ => EReal.coe_ne_bot _,(margin_score_concave ha hb).congr ?_⟩
    intro t _
    simp only [F,exp_weight_real,marginScore]
  have h := exp_concave_linear_shift hf (-(innerSL ℝ z).toLinearMap) 0
  simpa only [F,LinearMap.neg_apply,ContinuousLinearMap.coe_coe,innerSL_apply_apply,
    add_zero,mem_Iic] using h

theorem margin_score_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a U : ℝ} (ha : 0 < a) (hb : a ≤ Real.exp (-U)) {z : E} (hz : ‖z‖ ≤ 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ U} a
      (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) := by
  have hV : Convex ℝ {x : E | ‖x‖ ≤ U} := by
    simpa only [Metric.closedBall,dist_zero_right] using convex_closedBall (0:E) U
  refine exp_concave_subset (margin_halfspace ha hb z) hV ?_
  intro x hx
  change -inner ℝ z x ≤ U
  exact (neg_le_abs _).trans ((abs_real_inner_le_norm z x).trans
    ((mul_le_of_le_one_left (norm_nonneg x) hz).trans hx))

theorem logistic_exp_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ℝ) {z : E} (hz : ‖z‖ ≤ 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ U} (Real.exp (-2 * U) / 2)
      (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) := by
  have ha : 0 < Real.exp (-2 * U) / 2 := by positivity
  by_cases h : 0 ≤ U
  · exact margin_score_ball ha (by
      have H : Real.exp (-2 * U) ≤ Real.exp (-U) := Real.exp_le_exp.mpr (by linarith)
      linarith [Real.exp_pos (-U)]) hz
  · have he : {x : E | ‖x‖ ≤ U} = ∅ := by
      ext x
      exact iff_of_false (fun h' => h ((norm_nonneg x).trans h')) (notMem_empty _)
    rw [he]
    exact ⟨ha,fun _ => EReal.coe_ne_bot _,⟨convex_empty,by simp⟩⟩

end BanditRL.OnlineLearning.ExpConcavity
