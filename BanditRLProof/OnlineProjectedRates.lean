import BanditRLProof.OnlineProjectedCenters

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1 and Example 4.12, pp. 24 and 37–38.
For the entire loss scaled by the round number, the weighted center has expected excess at most 2G²/(μ(T+1)). Supply the canonical support selector for both guarantees.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem linear_expected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2)) (ht : 0 < T)
    (μ : ℝ) (hm : 0 < μ) (hc : ∀ i, curvature (fun x => (f x i : EReal)) V.carrier μ)
    (G : ℝ) (hb : ∀ i, ∀ x ∈ V.carrier,
      ∀ g ∈ SourceSubdifferential (fun z => (f z i : EReal)) x, ‖g‖ ≤ G)
    (p : SupportPolicy (E := E)) (hp : OracleLaw V p)
    (x₁ : E) (hx : x₁ ∈ V.carrier) (u : E) (hu : u ∈ V.carrier) :
    projectedGap V f indexWeight (fun t => 2 / (μ * ((t:ℝ)+1) * ((t:ℝ)+2))) x₁ p T u ≤
      2 * G^2 / (μ * ((T:ℝ)+1)) := by
  have he : (fun t : ℕ => 2 / (μ * ((t:ℝ)+1) * ((t:ℝ)+2))) =
      curvedStep (fun i => indexWeight i * μ) :=
    funext fun t => (index_step μ t).symm
  rw [he]
  exact (projected_weighted V f hs hf ht μ hm hc G hb indexWeight
    (fun i _ => index_positive i) p hp x₁ hx u hu).trans (index_budget μ G hm T ht)

theorem projected_rates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2)) (ht : 0 < T)
    (μ : ℝ) (hm : 0 < μ) (hc : ∀ i, curvature (fun x => (f x i : EReal)) V.carrier μ)
    (G : ℝ) (hb : ∀ i, ∀ x ∈ V.carrier,
      ∀ g ∈ SourceSubdifferential (fun z => (f z i : EReal)) x, ‖g‖ ≤ G)
    (x₁ : E) (hx : x₁ ∈ V.carrier) (u : E) (hu : u ∈ V.carrier) :
    projectedGap V f (fun _ => 1) (fun t => 1 / (μ * ((t:ℝ)+1))) x₁ canonicalPolicy T u ≤
        G^2 * (1 + Real.log T) / (2*μ*T) ∧
    projectedGap V f indexWeight (fun t => 2 / (μ * ((t:ℝ)+1) * ((t:ℝ)+2))) x₁ canonicalPolicy T u ≤
      2 * G^2 / (μ * ((T:ℝ)+1)) := by
  exact ⟨uniform_expected V f hs hf ht μ hm hc G hb canonicalPolicy
    (canonicalPolicy_legal V) x₁ hx u hu,linear_expected V f hs hf ht μ hm hc G hb
    canonicalPolicy (canonicalPolicy_legal V) x₁ hx u hu⟩

end BanditRL.OnlineTraining
