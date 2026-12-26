import BanditRLProof.OnlinePenaltyBall

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and the minimizer radius exercise, p. 38.
Use the earlier existence theorem for a continuous nonnegative risk. Every optimizer belongs to the ball under the unit origin cap, which supplies a feasible point attaining the ambient infimum.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem penalty_exists {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hc : Continuous (empirical f)) (hn : ∀ x, 0 ≤ empirical f x) :
    ∃ v, ∀ u, empirical (penaltySample μ f) v ≤ empirical (penaltySample μ f) u := by
  obtain ⟨v,hv⟩ := quadratic_minimum (empirical f) hc hn (μ / 2) (by positivity)
  refine ⟨v,fun u => ?_⟩
  rw [penalty_mean,penalty_mean]
  simpa only [add_comm] using hv u

theorem penalty_every_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hn : ∀ x, 0 ≤ empirical f x) (hz : empirical f 0 ≤ 1) (v : E)
    (hv : ∀ u, empirical (penaltySample μ f) v ≤ empirical (penaltySample μ f) u) :
    v ∈ (penaltyBall (E := E) μ).carrier := by
  exact penalty_sublevel μ hm f hn hz v (hv 0)

theorem penalty_minimum {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hc : Continuous (empirical f)) (hn : ∀ x, 0 ≤ empirical f x) (hz : empirical f 0 ≤ 1) :
    ∃ v ∈ (penaltyBall (E := E) μ).carrier,
      (∀ u, empirical (penaltySample μ f) v ≤ empirical (penaltySample μ f) u) ∧
      empirical (penaltySample μ f) v = sInf (Set.range (empirical (penaltySample μ f))) := by
  obtain ⟨v,hv⟩ := penalty_exists μ hm f hc hn
  refine ⟨v,penalty_every_minimum μ hm f hn hz v hv,hv,?_⟩
  apply Eq.symm
  apply IsLeast.csInf_eq
  refine ⟨Set.mem_range_self _,?_⟩
  rintro _ ⟨u,rfl⟩
  exact hv u

end BanditRL.OnlineTraining
