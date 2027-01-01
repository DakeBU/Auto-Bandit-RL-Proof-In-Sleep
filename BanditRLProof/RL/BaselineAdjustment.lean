import BanditRLProof.RL.BaselineExchange

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112-115.
Separate sufficient condition for Lemma 9.6. Subtract an integrable centered series from a supplied unbiased estimator with an almost sure unconditional sum.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem baseline_zero {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (γ : ℝ) (b : ℕ → Ω → ℝ) (s : ℕ → Ω → E)
    (hb : ∀ t, StronglyMeasurable[F t] (b t))
    (hs : ∀ t, Integrable (s t) μ) (hz : ∀ t, μ[s t | F t] =ᵐ[μ] (fun _ => 0))
    (hi : ∀ t, Integrable (fun ω => b t ω • s t ω) μ)
    (ha : Summable (fun t => ∫ ω, ‖γ^t • (b t ω • s t ω)‖ ∂μ)) :
    (∀ᵐ ω ∂μ, Summable (fun t => γ^t • (b t ω • s t ω))) ∧
    Integrable (fun ω => ∑' t, γ^t • (b t ω • s t ω)) μ ∧
    (∫ ω, ∑' t, γ^t • (b t ω • s t ω) ∂μ) = 0 := by
  let v := fun t ω => γ^t • (b t ω • s t ω)
  have hv (t : ℕ) : Integrable (v t) μ := (hi t).smul (γ^t)
  have he (t : ℕ) : (∫ ω, v t ω ∂μ) = 0 := by
    have hh := (centered_product μ F t (b t) (s t) (hb t) (hs t) (hz t) (hi t)).2
    unfold v
    rw [(hi t).integral_smul, hh, smul_zero]
  obtain ⟨h, hrest⟩ := absolute_exchange μ v hv ha he
  exact ⟨h.mono fun _ hw => hw.of_norm, hrest⟩

theorem subtract_baseline {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (γ : ℝ) (b : ℕ → Ω → ℝ) (s : ℕ → Ω → E)
    (hb : ∀ t, StronglyMeasurable[F t] (b t))
    (hs : ∀ t, Integrable (s t) μ) (hz : ∀ t, μ[s t | F t] =ᵐ[μ] (fun _ => 0))
    (hi : ∀ t, Integrable (fun ω => b t ω • s t ω) μ)
    (ha : Summable (fun t => ∫ ω, ‖γ^t • (b t ω • s t ω)‖ ∂μ))
    (q : ℕ → Ω → ℝ) (Y : Ω → E) (g : E) (hy : Integrable Y μ)
    (hq : ∀ᵐ ω ∂μ, HasSum (fun t => γ^t • (q t ω • s t ω)) (Y ω))
    (hg : (∫ ω, Y ω ∂μ) = g) :
    let D := fun t ω => γ^t • ((q t ω - b t ω) • s t ω)
    (∀ᵐ ω ∂μ, Summable (fun t => D t ω)) ∧
    Integrable (fun ω => ∑' t, D t ω) μ ∧ (∫ ω, ∑' t, D t ω ∂μ) = g := by
  intro D
  let Z := fun ω => ∑' t, γ^t • (b t ω • s t ω)
  obtain ⟨hsum,hZ,h0⟩ := baseline_zero μ F γ b s hb hs hz hi ha
  have hdiff : ∀ᵐ ω ∂μ, HasSum (fun t => D t ω) (Y ω - Z ω) := by
    filter_upwards [hq,hsum] with ω h1 h2
    simpa only [D, Z, sub_smul, smul_sub] using h1.sub h2.hasSum
  have he : (fun ω => ∑' t, D t ω) =ᵐ[μ] fun ω => Y ω - Z ω :=
    hdiff.mono fun _ hω => hω.tsum_eq
  refine ⟨hdiff.mono fun _ hω => hω.summable, (hy.sub hZ).congr he.symm, ?_⟩
  rw [integral_congr_ae he, integral_sub hy hZ, hg, h0, sub_zero]

end BanditRLProof.PolicyGradient
