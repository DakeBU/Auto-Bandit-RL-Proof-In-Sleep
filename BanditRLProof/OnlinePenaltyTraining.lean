import BanditRLProof.OnlineProjectedRates
import BanditRLProof.OnlinePenaltyMinimum
import BanditRLProof.OnlinePenaltyBound
import BanditRLProof.OnlineHingeTraining
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and Theorem 3.1, pp. 24–26 and 38.
For finite real training samples, the penalty preserves measurability and global supports. On the projection ball, verify the modulus and bound every permissible subgradient.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem penalty_measurable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2)) :
    Measurable (fun r : E × Fin N => penaltySample μ f r.1 r.2) := by
  exact Measurable.add (by fun_prop) hf

theorem penalty_training {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (R : ℝ) (hb : ∀ i x b, b ∈ SourceSubdifferential (fun v => (f v i : EReal)) x → ‖b‖ ≤ R) :
    (∀ i, SubdifferentiableOn fullSpace (fun x => (penaltySample μ f x i : EReal))) ∧
    (∀ i, curvature (fun x => (penaltySample μ f x i : EReal)) (penaltyBall μ).carrier μ) ∧
    ∀ i, ∀ x ∈ (penaltyBall (E := E) μ).carrier,
      ∀ g ∈ SourceSubdifferential (fun v => (penaltySample μ f v i : EReal)) x,
        ‖g‖ ≤ μ * Real.sqrt (2 / μ) + R := by
  refine ⟨fun i => penalty_global μ hm (fun z => f z i) (hs i),
    fun i => penalty_curvature μ (fun z => f z i) (hs i) _ (penaltyBall μ).convex,?_⟩
  intro i x hx g hg
  exact penalty_radius_bound μ hm (fun z => f z i) (hs i) R (hb i) x
    ((penalty_membership μ x).mp hx) g hg

end BanditRL.OnlineTraining
