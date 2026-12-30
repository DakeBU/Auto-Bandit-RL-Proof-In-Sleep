import BanditRLProof.OnlineSquareExp

namespace Tests.OnlineSquareExpCanary

open Set BanditRL.OnlineConvex BanditRL.OnlineLearning.Leader BanditRLProof.OFUL
open BanditRL.OnlineLearning.ExpConcavity

theorem verify_square_loss_chord_diagonal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {y : E} (hy : y ∈ V)
    (hf : IsExpConcaveOn V a (fun z => ((‖z - y‖^2 : ℝ) : EReal))) :
    2 * a * ‖y - y‖^2 ≤ 1 := square_loss_chord hV ha hy hf hy

theorem verify_square_loss_chord_exclude {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {y : E} (hy : y ∈ V) {x : E} (hx : x ∈ V)
    (hx' : 1 < 2 * a * ‖x - y‖^2) : ¬ IsExpConcaveOn V a (fun z => ((‖z - y‖^2 : ℝ) : EReal)) :=
  fun h => hx'.not_ge (square_loss_chord hV ha hy h hx)

theorem verify_square_loss_rank_one_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {a : ℝ} (ha : 0 < a) (u : E) :
    2 * a * (inner ℝ (0 : E) u)^2 ≤ ‖u‖^2 :=
  (square_loss_rank_one ha (0 : E)).2 (by simp) u

theorem verify_square_loss_rank_one_half {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (v : E) :
    (∀ u : E, 2 * (1/2:ℝ) * (inner ℝ v u)^2 ≤ ‖u‖^2) ↔
      2 * (1/2:ℝ) * ‖v‖^2 ≤ 1 := square_loss_rank_one (by norm_num) v

theorem verify_square_loss_exp_iff_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {V : Set E} (hV : Convex ℝ V) {a : ℝ} (ha : 0 < a) {y : E} (hy : y ∈ V) (hf : IsExpConcaveOn V a (fun z => ((‖z - y‖^2 : ℝ) : EReal)))
    {x : E} (hx : x ∈ V) (u : E) (hu : ‖u‖ = 1) :
    2 * a * (inner ℝ (x - y) u)^2 ≤ 1 := by
  simpa [hu] using (square_loss_exp_iff hV ha hy).1 hf x hx u

theorem verify_square_loss_exp_iff_converse {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (y : E) :
    IsExpConcaveOn (Metric.closedBall y 1) (1/2)
      (fun z : E => ((‖z - y‖^2 : ℝ) : EReal)) := by
  have ha : (0:ℝ) < 1/2 := by norm_num
  apply (square_loss_exp_iff (convex_closedBall y 1) ha
    (Metric.mem_closedBall_self zero_le_one)).2
  intro x hx
  refine (square_loss_rank_one ha (x - y)).2 ?_
  rw [Metric.mem_closedBall,dist_eq_norm] at hx
  have h := pow_le_pow_left₀ (norm_nonneg _) hx 2
  linarith

theorem verify_square_loss_exp_ball_unit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {y : E} (hy : ‖y‖ ≤ 1) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ 1} (1/8) (fun z => ((‖z - y‖^2 : ℝ) : EReal)) := by
  convert square_loss_exp_ball zero_lt_one hy using 1
  norm_num

theorem verify_square_loss_exp_ball_edge {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {R : ℝ} (hR : 0 < R) {y : E} (hy : ‖y‖ = R) :
    IsExpConcaveOn {x : E | ‖x‖ ≤ R} (1 / (2 * (2 * R)^2)) (fun z => ((‖z - y‖^2 : ℝ) : EReal)) :=
  square_loss_exp_ball hR hy.le

end Tests.OnlineSquareExpCanary
