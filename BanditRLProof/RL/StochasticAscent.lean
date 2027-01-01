import BanditRLProof.RL.StochasticBudget

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 116–117.
Lemma 9.9. A uniform upper bound controls the terminal value. Divide by the positive step and horizon, then compare the minimum of expected squared gradient norms with their average.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open scoped ENNReal
open BanditRL.OnlineLearning.GroupNorm

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem lemma_9_9 {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    {η σ : ℝ} (he : 0 < η) (hl : η ≤ 1 / β)
    (x₀ : E) (θ G : ℕ → Ω → E) (T : ℕ)
    (hp : stochasticPrefix μ J x₀ θ G η σ T) (hT : 0 < T) (U : ℝ) (hU : ∀ x, J x ≤ U) :
    1 / (T : ℝ) * (∑ t ∈ range T, ∫ w, ‖gradient J (θ t w)‖^2 ∂μ) ≤
      2 * (U - J x₀) / (η * T) + β * η * σ^2 := by
  obtain ⟨hm,h⟩ := stochastic_budget μ hb hs he hl x₀ θ G T hp
  have hi := smooth_integrable μ hb hs (θ T) (hp.2.1 _ le_rfl) hm
  have hu : (∫ w, J (θ T w) ∂μ) ≤ U := by
    simpa using integral_mono hi (integrable_const U) (fun w => hU (θ T w))
  have ht : 0 < (T : ℝ) := by exact_mod_cast hT
  field_simp
  linarith only [h,hu]

theorem least_expected_gradient {Ω E : Type*} [MeasurableSpace Ω]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E]
    [MeasurableSpace E] [BorelSpace E]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {J : E → ℝ} {β : ℝ}
    (hb : 0 < β) (hs : gradientSmooth J β)
    {η σ : ℝ} (he : 0 < η) (hl : η ≤ 1 / β)
    (x₀ : E) (θ G : ℕ → Ω → E) (T : ℕ)
    (hp : stochasticPrefix μ J x₀ θ G η σ T) (ht : 0 < T) (U : ℝ) (hU : ∀ x, J x ≤ U) :
    (range T).inf' (nonempty_range_iff.mpr ht.ne') (fun t => ∫ w, ‖gradient J (θ t w)‖^2 ∂μ) ≤
      2 * (U - J x₀) / (η * T) + β * η * σ^2 := by
  have h := lemma_9_9 μ hb hs he hl x₀ θ G T hp ht U hU
  rw [one_div,inv_mul_eq_div] at h
  exact (least_le_mean _ ht).trans h

end BanditRLProof.PolicyGradient
