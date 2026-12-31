import BanditRLProof.OnlineLogisticExp

namespace Tests.OnlineLogisticExpCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_exp_concave_subset_all {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {f : E → EReal} (hf : IsExpConcaveOn Set.univ a f)
    {W : Set E} (hW : Convex ℝ W) : IsExpConcaveOn W a f :=
  exp_concave_subset hf hW (subset_univ _)

theorem verify_exp_concave_subset_point {E : Type*} [AddCommGroup E] [Module ℝ E]
    {a : ℝ} {V : Set E} {f : E → EReal} (hf : IsExpConcaveOn V a f)
    {x : E} (hx : x ∈ V) : IsExpConcaveOn {x} a f :=
  exp_concave_subset hf (convex_singleton x) (singleton_subset_iff.mpr hx)

theorem verify_margin_halfspace_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (z : E) :
    IsExpConcaveOn {x : E | -inner ℝ z x ≤ 0} 1 (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) :=
  margin_halfspace zero_lt_one (by simp) z

theorem verify_margin_halfspace_edge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ℝ) (z : E) :
    IsExpConcaveOn {x : E | -inner ℝ z x ≤ U} (Real.exp (-U)) (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) :=
  margin_halfspace (Real.exp_pos _) le_rfl z

theorem verify_margin_score_ball_edge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (U : ℝ) {z : E} (hz : ‖z‖ ≤ 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ U} (Real.exp (-U)) (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) :=
  margin_score_ball (Real.exp_pos _) le_rfl hz

theorem verify_margin_score_ball_unit_vector {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a U : ℝ} (ha : 0 < a) (hb : a ≤ Real.exp (-U)) {z : E} (hz : ‖z‖ = 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ U} a (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) :=
  margin_score_ball ha hb hz.le

theorem verify_logistic_exp_ball_zero_radius {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {z : E} (hz : ‖z‖ ≤ 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ 0} (1/2) (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) := by
  simpa using logistic_exp_ball 0 hz

theorem verify_logistic_exp_ball_negative {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {z : E} (hz : ‖z‖ ≤ 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ -1} (Real.exp 2 / 2) (fun x => ((Real.log (1 + Real.exp (-inner ℝ z x)) : ℝ) : EReal)) := by
  convert logistic_exp_ball (-1) hz using 1
  norm_num

end Tests.OnlineLogisticExpCanary
