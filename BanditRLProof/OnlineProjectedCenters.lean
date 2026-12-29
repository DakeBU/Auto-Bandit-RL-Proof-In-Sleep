import BanditRLProof.OnlineProjectedConversion

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1 and Example 4.12, pp. 24 and 37–38.
Example 4.12. Identify both centers and the explicit logarithmic expected excess bound for uniform weights.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem uniform_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℕ) (X : ℕ → E) :
    (range T).centerMass (fun _ => (1:ℝ)) X = (T:ℝ)⁻¹ • (∑ t ∈ range T, X t) := by
  simp [Finset.centerMass]

theorem weighted_center {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (T : ℕ) (X : ℕ → E) :
    (range T).centerMass indexWeight X =
      ((2:ℝ) / ((T:ℝ)*((T:ℝ)+1))) • (∑ t ∈ range T, ((t:ℝ)+1) • X t) := by
  rw [Finset.centerMass,index_mass]
  simp only [indexWeight,inv_div]

theorem uniform_expected {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (hf : Measurable (fun r : E × Fin N => f r.1 r.2)) (ht : 0 < T)
    (μ : ℝ) (hm : 0 < μ) (hc : ∀ i, curvature (fun x => (f x i : EReal)) V.carrier μ)
    (G : ℝ) (hb : ∀ i, ∀ x ∈ V.carrier,
      ∀ g ∈ SourceSubdifferential (fun z => (f z i : EReal)) x, ‖g‖ ≤ G)
    (p : SupportPolicy (E := E)) (hp : OracleLaw V p)
    (x₁ : E) (hx : x₁ ∈ V.carrier) (u : E) (hu : u ∈ V.carrier) :
    projectedGap V f (fun _ => 1) (fun t => 1 / (μ * ((t:ℝ)+1))) x₁ p T u ≤
      G^2 * (1 + Real.log T) / (2*μ*T) := by
  have he : (fun t : ℕ => 1 / (μ * ((t:ℝ)+1))) =
      curvedStep (fun _ => 1 * μ) := by
    funext t
    rw [constant_step,one_mul,one_div,mul_comm]
  rw [he]
  exact (projected_weighted V f hs hf ht μ hm hc G hb (fun _ => 1) (fun _ _ => one_pos)
    p hp x₁ hx u hu).trans (uniform_budget μ G hm T ht)

end BanditRL.OnlineTraining
