import BanditRLProof.OnlineWeightedSupport

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12, pp. 24 and 37–38.
The selected feedback on each finite tape has the scaled norm bound. Apply Theorem 4.7 with the corresponding scaled moduli before introducing a sampling law.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem weighted_support {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (G : ℝ) (hb : ∀ i, ∀ x ∈ V.carrier,
      ∀ g ∈ SourceSubdifferential (fun z => (f z i : EReal)) x, ‖g‖ ≤ G)
    (α : ℕ → ℝ) (ha : ∀ t < T, 0 < α t) (ω : Fin T → Fin N)
    (η : ℕ → ℝ) (p : SupportPolicy (E := E)) (hp : OracleLaw V p)
    (x₁ : E) (hx : x₁ ∈ V.carrier)
    (t : ℕ) (ht : t < T) :
    ‖selected V η (tapeLoss f α ω) x₁ p t‖ ≤ α t * G := by
  let i := if h : t < T then ω ⟨t,h⟩ else 0
  have hsub : ∀ j < T, SubdifferentiableOn V (tapeLoss f α ω j) := by
    intro j hj
    let k := if h : j < T then ω ⟨j,h⟩ else 0
    exact feasible_rescale V (fun x => f x k) (hs k) (α j) (ha j hj)
  have h := oracle_feedback V η (tapeLoss f α ω) x₁ p hx T hp hsub t ht
  exact scaled_support V (fun x => f x i) (hs i) (α t) (ha t ht) _
    (output_mem V η (tapeLoss f α ω) x₁ p hx t) G (hb i) _ h

theorem weighted_regret {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (V : Domain (E := E)) {N T : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hs : ∀ i, SubdifferentiableOn fullSpace (fun x => (f x i : EReal)))
    (μ : ℝ) (hm : 0 < μ) (hc : ∀ i, curvature (fun x => (f x i : EReal)) V.carrier μ)
    (G : ℝ) (hb : ∀ i, ∀ x ∈ V.carrier,
      ∀ g ∈ SourceSubdifferential (fun z => (f z i : EReal)) x, ‖g‖ ≤ G)
    (α : ℕ → ℝ) (ha : ∀ t < T, 0 < α t) (ω : Fin T → Fin N)
    (p : SupportPolicy (E := E)) (hp : OracleLaw V p)
    (x₁ : E) (hx : x₁ ∈ V.carrier)
    (u : E) (hu : u ∈ V.carrier) :
    regret V (curvedStep (fun i => α i * μ)) (tapeLoss f α ω) x₁ p u T ≤
      (∑ t ∈ range T, (α t * G)^2 / (∑ i ∈ range (t+1), α i * μ)) / 2 := by
  let η := curvedStep (fun i => α i * μ)
  have hsub : ∀ t < T, SubdifferentiableOn V (tapeLoss f α ω t) := by
    intro t ht
    let k := if h : t < T then ω ⟨t,h⟩ else 0
    exact feasible_rescale V (fun x => f x k) (hs k) (α t) (ha t ht)
  have hcur : ∀ t < T, curvature (tapeLoss f α ω t) V.carrier (α t * μ) := by
    intro t ht
    let k := if h : t < T then ω ⟨t,h⟩ else 0
    exact curvature_scale V (fun x => f x k) μ (hc k) (α t) (ha t ht)
  have hpos (i : ℕ) (hi : i < T) : 0 < α i * μ := mul_pos (ha i hi) hm
  have hg := oracle_feedback V η (tapeLoss f α ω) x₁ p hx T hp hsub
  apply (theorem_4_7 V (fun i => α i * μ) (tapeLoss f α ω) x₁ p T hx
    hsub hpos hcur hg u hu).trans
  apply div_le_div_of_nonneg_right _ (by norm_num)
  apply sum_le_sum
  intro t ht
  have ht' := mem_range.mp ht
  have hd := prefix_positive (fun i => α i * μ) t (fun i hi => hpos i (hi.trans_lt ht'))
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
    (weighted_support V f hs G hb α ha ω η p hp x₁ hx t ht') 2) hd.le

end BanditRL.OnlineTraining
