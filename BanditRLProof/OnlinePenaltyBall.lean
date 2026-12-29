import BanditRLProof.OnlinePenaltyMean

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and the minimizer radius exercise, p. 38.
The radius exercise in Example 4.12. The closed ball contains the whole sublevel through zero if the nonnegative data risk is at most one there.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

def penaltyBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) : Domain (E := E) :=
  ⟨Metric.closedBall 0 (Real.sqrt (2 / μ)), ⟨0, Metric.mem_closedBall_self (Real.sqrt_nonneg _)⟩,
    Metric.isClosed_closedBall, convex_closedBall _ _⟩

theorem penalty_membership {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (x : E) :
    x ∈ (penaltyBall (E := E) μ).carrier ↔ ‖x‖ ≤ Real.sqrt (2 / μ) := by
  change x ∈ Metric.closedBall 0 _ ↔ _
  rw [Metric.mem_closedBall,dist_zero_right]

theorem penalty_start {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] (μ : ℝ) :
    (0 : E) ∈ (penaltyBall (E := E) μ).carrier := by
  rw [penalty_membership,norm_zero]
  exact Real.sqrt_nonneg _

theorem penalty_sublevel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hn : ∀ x, 0 ≤ empirical f x) (hz : empirical f 0 ≤ 1) (x : E)
    (hx : empirical (penaltySample μ f) x ≤ empirical (penaltySample μ f) 0) :
    x ∈ (penaltyBall (E := E) μ).carrier := by
  rw [penalty_origin] at hx
  have he := (penalty_floor μ hm f hn x).trans (hx.trans hz)
  rw [penalty_membership,Real.le_sqrt (norm_nonneg _) (by positivity)]
  exact (le_div_iff₀ hm).mpr (by linarith)

end BanditRL.OnlineTraining
