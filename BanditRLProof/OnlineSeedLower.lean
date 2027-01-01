import BanditRLProof.OnlineMeanRegret

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.3, pp. 50–51.
Apply the deterministic result to the mean rule. One common sequence and comparator give a lower bound in expectation under the given law of the internal seed.
-/

open Finset MeasureTheory BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

theorem seeded_lower_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Domain (E := E))
    (hV : Bornology.IsBounded V.carrier) (hD : 0 < Metric.diam V.carrier)
    (A : Ω → LinearPolicy (E := E)) (hi : ∀ t u, Integrable (fun ω => A ω t u) μ)
    (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E, (∀ t < n, ‖g t‖ = L) ∧
      ∃ y ∈ V.carrier, Integrable (fun ω => linearCost (A ω) g y n) μ ∧
        Real.sqrt 2 * L * Metric.diam V.carrier * Real.sqrt (n:ℝ) / 4 ≤
          (∫ ω, linearCost (A ω) g y n ∂μ) := by
  obtain ⟨g,hg,y,hy,hr⟩ := signed_olo_lower V hV hD (meanLinearPolicy μ A) L hL n
  refine ⟨g,hg,y,hy,seeded_linear_integrable μ A hi g n y,?_⟩
  rw [seeded_mean_cost μ A hi g n y]
  exact hr

theorem remark_5_3 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (V : Domain (E := E))
    (hV : Bornology.IsBounded V.carrier) (hD : 0 < Metric.diam V.carrier)
    (A : Ω → LinearPolicy (E := E)) (hm : ∀ t u, AEStronglyMeasurable (fun ω => A ω t u) μ)
    (ha : ∀ t u, ∀ᵐ ω ∂μ, A ω t u ∈ V.carrier)
    (L : ℝ) (hL : 0 ≤ L) (n : ℕ) :
    ∃ g : ℕ → E, (∀ t < n, ‖g t‖ = L) ∧
      (∀ᵐ ω ∂μ, ∀ t < n, linearRun (A ω) g t ∈ V.carrier) ∧
      ∃ y ∈ V.carrier, Integrable (fun ω => linearCost (A ω) g y n) μ ∧
        Real.sqrt 2 * L * Metric.diam V.carrier * Real.sqrt (n:ℝ) / 4 ≤
          (∫ ω, linearCost (A ω) g y n ∂μ) := by
  have hi := policy_seed_integrable μ V hV A hm ha
  obtain ⟨g,hg,hy⟩ := seeded_lower_integrable μ V hV hD A hi L hL n
  exact ⟨g,hg,seeded_linear_legal μ V A ha g n,hy⟩

end BanditRL.OnlineLower
