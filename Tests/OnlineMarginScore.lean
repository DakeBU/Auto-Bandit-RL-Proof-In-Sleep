import BanditRLProof.OnlineMarginScore

namespace Tests.OnlineMarginScoreCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_margin_score_deriv_smooth (a : ℝ) : Differentiable ℝ (marginScore a) :=
  fun t => (margin_score_deriv a t).differentiableAt

theorem verify_margin_score_deriv_zero (t : ℝ) : deriv (marginScore 0) t = 0 := by
  rw [(margin_score_deriv 0 t).deriv]
  simp [marginRate]

theorem verify_margin_rate_deriv_smooth (a : ℝ) : Differentiable ℝ (marginRate a) :=
  fun t => (margin_rate_deriv a t).differentiableAt

theorem verify_margin_rate_deriv_zero (t : ℝ) : deriv (marginRate 0) t = 0 := by
  rw [(margin_rate_deriv 0 t).deriv]
  simp

theorem verify_margin_sigmoid_bound_edge (t : ℝ) : (1 + Real.exp (-t)) * Real.sigmoid t ≤ 1 :=
  margin_sigmoid_bound.mpr le_rfl

theorem verify_margin_sigmoid_bound_fail {a t : ℝ} (h : Real.exp (-t) < a) :
    1 < (1 + a) * Real.sigmoid t :=
  lt_of_not_ge (fun e => h.not_ge (margin_sigmoid_bound.mp e))

theorem verify_margin_score_concave_edge (U : ℝ) :
    ConcaveOn ℝ (Iic U) (marginScore (Real.exp (-U))) :=
  margin_score_concave (Real.exp_pos _) le_rfl

theorem verify_margin_score_concave_zero :
    ConcaveOn ℝ (Iic 0) (marginScore 1) :=
  margin_score_concave zero_lt_one (by simp)

end Tests.OnlineMarginScoreCanary
