import BanditRLProof.RL.BaselineAdjustment

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112-115.
Bounded sufficient condition for Lemma 9.6. A uniform bound on each factor gives geometric domination under a discount in the half-open unit interval.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem bounded_charges {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (b : ℕ → Ω → ℝ) (s : ℕ → Ω → E)
    (hb : ∀ t, StronglyMeasurable[F t] (b t)) (hs : ∀ t, Integrable (s t) μ)
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbound : ∀ t, ∀ᵐ ω ∂μ, |b t ω| ≤ B ∧ ‖s t ω‖ ≤ M) :
    (∀ t, Integrable (fun ω => b t ω • s t ω) μ) ∧
    Summable (fun t => ∫ ω, ‖γ^t • (b t ω • s t ω)‖ ∂μ) := by
  have hm (t : ℕ) : ∀ᵐ ω ∂μ, ‖b t ω • s t ω‖ ≤ B * M := by
    filter_upwards [hbound t] with ω h
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul h.1 h.2 (norm_nonneg _) hB
  have hi (t : ℕ) : Integrable (fun ω => b t ω • s t ω) μ :=
    (integrable_const (B*M)).mono
      (((hb t).mono (F.le t)).aestronglyMeasurable.smul (hs t).1)
      (by simpa only [Real.norm_of_nonneg (mul_nonneg hB hM)] using hm t)
  refine ⟨hi, Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
    (fun t => ?_) ((summable_geometric_of_lt_one hγ hlt).mul_right (B*M))⟩
  have he : (∫ _ : Ω, γ^t * (B*M) ∂μ) = γ^t * (B*M) := by simp
  rw [← he]
  refine integral_mono_ae ((hi t).smul (γ^t)).norm (integrable_const _) ?_
  filter_upwards [hm t] with ω hw
  simp only [norm_smul, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hγ t)]
  rw [norm_smul, Real.norm_eq_abs] at hw
  exact mul_le_mul_of_nonneg_left hw (pow_nonneg hγ t)

theorem bounded_baseline {Ω E : Type*} [mΩ : MeasurableSpace Ω] [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Filtration ℕ mΩ) (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (b : ℕ → Ω → ℝ) (s : ℕ → Ω → E)
    (hb : ∀ t, StronglyMeasurable[F t] (b t)) (hs : ∀ t, Integrable (s t) μ)
    (hz : ∀ t, μ[s t | F t] =ᵐ[μ] (fun _ => 0))
    (B M : ℝ) (hB : 0 ≤ B) (hM : 0 ≤ M)
    (hbound : ∀ t, ∀ᵐ ω ∂μ, |b t ω| ≤ B ∧ ‖s t ω‖ ≤ M)
    (q : ℕ → Ω → ℝ) (Y : Ω → E) (g : E) (hy : Integrable Y μ)
    (hq : ∀ᵐ ω ∂μ, HasSum (fun t => γ^t • (q t ω • s t ω)) (Y ω))
    (hg : (∫ ω, Y ω ∂μ) = g) :
    let D := fun t ω => γ^t • ((q t ω - b t ω) • s t ω)
    (∫ ω, ∑' t, γ^t • (b t ω • s t ω) ∂μ) = 0 ∧
    (∀ᵐ ω ∂μ, Summable (fun t => D t ω)) ∧
    Integrable (fun ω => ∑' t, D t ω) μ ∧ (∫ ω, ∑' t, D t ω ∂μ) = g := by
  obtain ⟨hi,ha⟩ := bounded_charges μ F γ hγ hlt b s hb hs B M hB hM hbound
  exact ⟨(baseline_zero μ F γ b s hb hs hz hi ha).2.2,
    subtract_baseline μ F γ b s hb hs hz hi ha q Y g hy hq hg⟩

end BanditRLProof.PolicyGradient
