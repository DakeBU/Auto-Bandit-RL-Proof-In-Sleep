import BanditRLProof.OnlinePenaltyTraining

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and Theorem 3.1, pp. 24–26 and 38.
Select a global optimizer before the horizon is chosen. Use this same comparator and zero start for both projected prediction averages in Example 4.12.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

def penaltyGuarantee {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (μ R : ℝ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) : Prop :=
  let V := penaltyBall (E := E) μ
  let L := penaltySample μ f
  let G := μ * Real.sqrt (2 / μ) + R
  ∃ u ∈ V.carrier, (∀ x, empirical L u ≤ empirical L x) ∧
    empirical L u = sInf (Set.range (empirical L)) ∧
    ∀ T : ℕ, 0 < T →
      projectedGap V L (fun _ => 1) (fun t => 1 / (μ * ((t:ℝ)+1))) 0 canonicalPolicy T u ≤
        G^2 * (1 + Real.log T) / (2*μ*T) ∧
      projectedGap V L indexWeight (fun t => 2 / (μ * ((t:ℝ)+1) * ((t:ℝ)+2))) 0 canonicalPolicy T u ≤
        2 * G^2 / (μ * ((T:ℝ)+1))

theorem penalty_rates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hc : Continuous (empirical f)) (hn : ∀ x, 0 ≤ empirical f x) (h0 : empirical f 0 ≤ 1)
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2))
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (R : ℝ) (hb : ∀ i x b, b ∈ SourceSubdifferential (fun v => (f v i : EReal)) x → ‖b‖ ≤ R) :
    penaltyGuarantee μ R f := by
  obtain ⟨u,hu,hu',hval⟩ := penalty_minimum μ hm f hc hn h0
  obtain ⟨hs',hc',hb'⟩ := penalty_training μ hm f hs R hb
  refine ⟨u,hu,hu',hval,?_⟩
  intro T ht
  exact projected_rates (penaltyBall μ) (penaltySample μ f) hs' (penalty_measurable μ f hf)
    ht μ hm hc' _ hb' 0 (penalty_start μ) u hu

end BanditRL.OnlineTraining
