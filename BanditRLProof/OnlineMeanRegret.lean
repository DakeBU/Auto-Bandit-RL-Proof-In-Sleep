import BanditRLProof.OnlineSeedPolicy

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 5.3, pp. 50–51.
Along any fixed vector sequence the seeded actions are feasible almost surely. Against one fixed comparator the expected regret equals the regret of the mean rule.
-/

open Finset MeasureTheory BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

theorem seeded_linear_legal {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (V : Domain (E := E))
    (A : Ω → LinearPolicy (E := E)) (ha : ∀ t u, ∀ᵐ ω ∂μ, A ω t u ∈ V.carrier)
    (g : ℕ → E) (n : ℕ) :
    ∀ᵐ ω ∂μ, ∀ t < n, linearRun (A ω) g t ∈ V.carrier := by
  have he : ∀ᵐ ω ∂μ, ∀ t : ℕ, linearRun (A ω) g t ∈ V.carrier :=
    ae_all_iff.mpr (fun t => ha t (fun i => g i.val))
  filter_upwards [he] with ω hω
  exact fun t _ => hω t

theorem seeded_linear_integrable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → LinearPolicy (E := E))
    (hi : ∀ t u, Integrable (fun ω => A ω t u) μ) (g : ℕ → E) (n : ℕ) (y : E) :
    Integrable (fun ω => linearCost (A ω) g y n) μ := by
  have hs (t : ℕ) (_ : t ∈ range n) :
      Integrable (fun ω => linearLoss (g t) (linearRun (A ω) g t)) μ :=
    (hi t (fun i => g i.val)).const_inner (g t)
  unfold linearCost BanditRL.OnlineLearning.comparatorRegret
  exact (integrable_finset_sum (range n) hs).sub (integrable_const _)

theorem seeded_mean_cost {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ] (A : Ω → LinearPolicy (E := E))
    (hi : ∀ t u, Integrable (fun ω => A ω t u) μ) (g : ℕ → E) (n : ℕ) (y : E) :
    (∫ ω, linearCost (A ω) g y n ∂μ) = linearCost (meanLinearPolicy μ A) g y n := by
  have hs (t : ℕ) (_ : t ∈ range n) :
      Integrable (fun ω => linearLoss (g t) (linearRun (A ω) g t)) μ :=
    (hi t (fun i => g i.val)).const_inner (g t)
  unfold linearCost BanditRL.OnlineLearning.comparatorRegret
  rw [integral_sub (integrable_finset_sum (range n) hs) (integrable_const _),
    integral_finset_sum _ hs,integral_const,probReal_univ,one_smul]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  rw [mean_linear_run]
  exact integral_inner (𝕜 := ℝ) (hi t (fun i => g i.val)) (g t)

end BanditRL.OnlineLower
