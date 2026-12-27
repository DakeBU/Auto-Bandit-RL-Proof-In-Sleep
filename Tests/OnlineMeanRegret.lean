import BanditRLProof.OnlineMeanRegret
import Tests.OnlineSeedPolicy
import Mathlib.Tactic

open Finset MeasureTheory BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace Tests.OnlineMeanRegretCanary

open BanditRL.OnlineLower Tests.OnlineSeedPolicyCanary

theorem fixed_seed (t : ℕ) (u : Fin t → ℝ) :
    meanLinearPolicy (Measure.dirac true) seeded t u = 2 := by
  simp [meanLinearPolicy,seeded]

theorem fixed_seed_other (t : ℕ) (u : Fin t → ℝ) :
    meanLinearPolicy (Measure.dirac false) seeded t u = 5 := by
  simp [meanLinearPolicy,seeded]

theorem legal_all (μ : Measure Bool) (g : ℕ → ℝ) (n : ℕ) :
    ∀ᵐ b ∂μ, ∀ t < n, linearRun (seeded b) g t ∈ interval.carrier :=
  seeded_linear_legal μ interval seeded (both_legal μ) g n

theorem measurable_regret (μ : Measure Bool) [IsProbabilityMeasure μ]
    (g : ℕ → ℝ) (n : ℕ) (y : ℝ) :
    Integrable (fun b => linearCost (seeded b) g y n) μ :=
  seeded_linear_integrable μ seeded (bounded_integral μ) g n y

theorem no_rounds (μ : Measure Bool) [IsProbabilityMeasure μ]
    (g : ℕ → ℝ) (y : ℝ) :
    (∫ b, linearCost (seeded b) g y 0 ∂μ) = 0 := by
  rw [seeded_mean_cost μ seeded (bounded_integral μ)]
  simp [linearCost,BanditRL.OnlineLearning.comparatorRegret]

theorem mean_regret (μ : Measure Bool) [IsProbabilityMeasure μ] (g : ℕ → ℝ) (y : ℝ) :
    (∫ b, linearCost (seeded b) g y 2 ∂μ) =
      linearCost (meanLinearPolicy μ seeded) g y 2 :=
  seeded_mean_cost μ seeded (bounded_integral μ) g 2 y

end Tests.OnlineMeanRegretCanary
