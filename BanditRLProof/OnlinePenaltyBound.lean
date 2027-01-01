import BanditRLProof.OnlinePenaltyImage

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1 and Example 4.12, pp. 34 and 38.
A norm cap B at the evaluation point and R for the original supports yields λB+R for every regularized support. Apply it on the closed ball of radius √(2/λ).
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem penalty_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) (f : E → ℝ) (hc : ConvexOn ℝ Set.univ f) (x : E) (B R : ℝ)
    (hx : ‖x‖ ≤ B) (hb : ∀ b ∈ SourceSubdifferential (fun z => (f z : EReal)) x, ‖b‖ ≤ R)
    (g : E) (hg : g ∈ SourceSubdifferential (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) x) :
    ‖g‖ ≤ μ * B + R := by
  rw [penalty_image μ hm f hc x] at hg
  obtain ⟨b,hb',rfl⟩ := hg
  refine (norm_add_le _ _).trans (add_le_add ?_ (hb b hb'))
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos hm]
  exact mul_le_mul_of_nonneg_left hx hm.le

theorem penalty_radius_bound {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℝ) (hm : 0 < μ) (f : E → ℝ) (hs : SubdifferentiableOn fullSpace (fun z => (f z : EReal))) (R : ℝ)
    (hb : ∀ x b, b ∈ SourceSubdifferential (fun z => (f z : EReal)) x → ‖b‖ ≤ R)
    (x : E) (hx : ‖x‖ ≤ Real.sqrt (2 / μ))
    (g : E) (hg : g ∈ SourceSubdifferential (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) x) :
    ‖g‖ ≤ μ * Real.sqrt (2 / μ) + R := by
  exact penalty_bound μ hm f (theorem_2_21 f Set.univ convex_univ hs.2) x _ R hx
    (fun b h => hb x b h) g hg

end BanditRL.OnlineTraining
