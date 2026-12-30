import BanditRLProof.OnlineExpHessian

/-!
Orabona, arXiv 1912.13213v10, Chapter 7, pp. 124–125, Theorem 7.35 (sufficiency only) and Example 7.36.
Recover the exact rank-one condition for squared distance and the common parameter on a ball.
-/

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL

noncomputable section

namespace BanditRL.OnlineLearning.ExpConcavity

theorem square_loss_chord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a)
    {y : E} (hy : y ∈ V) (hf : IsExpConcaveOn V a (fun z => ((‖z - y‖^2 : ℝ) : EReal))) {x : E} (hx : x ∈ V) :
    2 * a * ‖x - y‖^2 ≤ 1 := by
  have H := (exp_concave_chords hV ha
    (fun z _ => (square_loss_gradient y z).differentiableAt)
    (fun z _ => (square_loss_hessian y z).differentiableAt)
    hf.2.1 (fun _ _ => rfl)).1 hf x hx y hy
  let p (t : ℝ) := 2 * a * (inner ℝ (weightPath x y t - y) (y - x))^2
  have hp : Continuous p := by unfold p weightPath; fun_prop
  have h0 : (0:ℝ) ∈ closure (Ioo (0:ℝ) 1) := by
    rw [closure_Ioo zero_ne_one]
    exact left_mem_Icc.mpr zero_le_one
  have H0 : p 0 ≤ ‖y - x‖^2 := by
    refine ContinuousWithinAt.closure_le h0 hp.continuousWithinAt
      (continuousWithinAt_const (b := ‖y - x‖^2)) ?_
    intro t ht
    have K := H t ht
    rw [weightSlope,weightBend,(square_loss_gradient y _).gradient,
      (square_loss_hessian y _).fderiv,ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply,real_inner_smul_left,real_inner_smul_left,
      real_inner_self_eq_norm_sq] at K
    unfold p
    linarith
  unfold p at H0
  rw [norm_sub_rev y x,show y - x = -(x - y) by abel] at H0
  simp only [weightPath,zero_smul,add_zero,inner_neg_right,real_inner_self_eq_norm_sq,
    neg_sq] at H0
  by_cases he : x - y = 0
  · simp [he]
  apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr he) 2)
  linarith

theorem square_loss_rank_one {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℝ} (ha : 0 < a) (v : E) :
    (∀ u : E, 2 * a * (inner ℝ v u)^2 ≤ ‖u‖^2) ↔ 2 * a * ‖v‖^2 ≤ 1 := by
  constructor
  · intro h
    have H := h v
    rw [real_inner_self_eq_norm_sq] at H
    by_cases hv : v = 0
    · simp [hv]
    apply le_of_mul_le_mul_right _ (pow_pos (norm_pos_iff.mpr hv) 2)
    linarith
  · intro h u
    have H := pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm v u) 2
    rw [sq_abs,mul_pow] at H
    calc
      _ ≤ 2 * a * (‖v‖^2 * ‖u‖^2) := mul_le_mul_of_nonneg_left H (by positivity)
      _ = (2 * a * ‖v‖^2) * ‖u‖^2 := by ring
      _ ≤ 1 * ‖u‖^2 := mul_le_mul_of_nonneg_right h (sq_nonneg _)
      _ = _ := one_mul _

theorem square_loss_exp_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a)
    {y : E} (hy : y ∈ V) :
    IsExpConcaveOn V a (fun z => ((‖z - y‖^2 : ℝ) : EReal)) ↔
      ∀ x ∈ V, ∀ u : E, 2 * a * (inner ℝ (x - y) u)^2 ≤ ‖u‖^2 := by
  constructor
  · intro hf x hx
    exact (square_loss_rank_one ha (x - y)).2 (square_loss_chord hV ha hy hf hx)
  · intro h
    refine exp_concave_of_hessian hV ha
      (fun z _ => (square_loss_gradient y z).differentiableAt)
      (fun z _ => (square_loss_hessian y z).differentiableAt)
      (fun z => EReal.coe_ne_bot _) (fun _ _ => rfl) ?_
    intro x hx u
    rw [(square_loss_gradient y _).gradient,(square_loss_hessian y _).fderiv,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,real_inner_smul_left,
      real_inner_smul_left,real_inner_self_eq_norm_sq]
    linarith [h x hx u]

theorem square_loss_exp_ball {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} (hR : 0 < R) {y : E} (hy : ‖y‖ ≤ R) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ R} (1 / (2 * (2 * R)^2)) (fun z => ((‖z - y‖^2 : ℝ) : EReal)) := by
  have hV : Convex ℝ {x : E | ‖x‖ ≤ R} := by
    simpa only [Metric.closedBall,dist_zero_right] using convex_closedBall (0:E) R
  have ha : 0 < 1 / (2 * (2 * R)^2) := by positivity
  apply (square_loss_exp_iff hV ha (y := y) hy).2
  intro x hx
  refine (square_loss_rank_one ha (x - y)).2 ?_
  change ‖x‖ ≤ R at hx
  have h : ‖x - y‖ ≤ 2 * R := by linarith [norm_sub_le x y]
  have H := pow_le_pow_left₀ (norm_nonneg _) h 2
  field_simp
  linarith

end BanditRL.OnlineLearning.ExpConcavity
