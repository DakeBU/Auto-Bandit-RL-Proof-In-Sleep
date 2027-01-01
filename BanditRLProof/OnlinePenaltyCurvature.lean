import BanditRLProof.OnlinePenaltySupport

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 4.1 and Example 4.12, pp. 34 and 38.
Removing the quadratic leaves a convex component. Translate the real chord bound on every convex set into the common curvature predicate.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem penalty_chord {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (f : E → ℝ) (hc : ConvexOn ℝ Set.univ f) (V : Set E) (hv : Convex ℝ V) :
    curvature (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) V μ := by
  have h : StrongConvexOn V μ (fun z => μ / 2 * ‖z‖^2 + f z) := by
    rw [strongConvexOn_iff_convex]
    simp only [add_sub_cancel_left]
    exact hc.subset (Set.subset_univ _) hv
  refine ⟨hv,?_⟩
  intro x hx y hy a ha ha'
  have hi := h.2 hx hy ha.le (sub_nonneg.mpr ha'.le) (by ring)
  rw [← EReal.coe_mul,← EReal.coe_mul,← EReal.coe_add,← EReal.coe_sub,EReal.coe_le_coe_iff]
  simpa only [smul_eq_mul,mul_assoc,mul_comm,mul_left_comm] using hi

theorem penalty_curvature {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℝ) (f : E → ℝ) (hs : SubdifferentiableOn fullSpace (fun z => (f z : EReal))) (V : Set E) (hv : Convex ℝ V) :
    curvature (fun z => ((μ / 2 * ‖z‖^2 + f z : ℝ) : EReal)) V μ := by
  exact penalty_chord μ f (theorem_2_21 f Set.univ (convex_univ) hs.2) V hv

end BanditRL.OnlineTraining
