import BanditRLProof.RL.RefinedOccupancy
import Tests.RefinedEvent
import Tests.RefinedCounting

namespace Tests.RefinedOccupancyCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.RefinedEventCanary
open Tests.RefinedCountingCanary

theorem occupancy_unit {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : Ω → ℕ → ℕ → Fin 1) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : followsModel μ M s₀ 1 1 x a π) (δ : ℝ) :
    (∫ ω, ∫ p, refinedPrice 1 1 δ (x ω) (a ω) 0 0 p
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 0) 0 ∂μ) =
      ∫ ω, refinedPrice 1 1 δ (x ω) (a ω) 0 0 (x ω 0 0,a ω 0 0) ∂μ :=
  refined_occupancy μ M s₀ 1 1 x a π hr δ 0 0 (by decide) (by decide)

theorem occupancy_larger {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 2 4 x a π) (δ : ℝ) :
    (∫ ω, ∫ p, refinedPrice 2 4 δ (x ω) (a ω) 3 1 p
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 3) 1 ∂μ) =
      ∫ ω, refinedPrice 2 4 δ (x ω) (a ω) 3 1 (x ω 3 1,a ω 3 1) ∂μ :=
  refined_occupancy μ M s₀ 2 4 x a π hr δ 3 1 (by decide) (by decide)

theorem expected_unit {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : Ω → ℕ → ℕ → Fin 1) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : followsModel μ M s₀ 1 1 x a π) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) :
    (∫ ω, occupiedCosts M s₀ 1 1 δ (x ω) (a ω) (π ω) ∂μ) ≤
      16 * refinedScale 1 1 1 1 δ :=
  mean_refined_charge μ M s₀ 1 1 x a π hr δ (by decide) (by decide) hd hu

theorem expected_larger {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 2 4 x a π) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) :
    (∫ ω, occupiedCosts M s₀ 2 4 δ (x ω) (a ω) (π ω) ∂μ) ≤
      16 * refinedScale 3 2 2 4 δ :=
  mean_refined_charge μ M s₀ 2 4 x a π hr δ (by decide) (by decide) hd hu

theorem no_failure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G B : Ω → ℝ)
    (hg : ∀ ω, G ω ≤ 2) (hn : ∀ ω, 0 ≤ B ω) (hs : ∀ ω, G ω ≤ B ω) :
    (∫ ω, G ω ∂μ) ≤ ∫ ω, B ω ∂μ := by
  simpa using charged_expectation μ G B 2 0 (by norm_num) Set.univ MeasurableSet.univ
    (by simp) hg hn (fun ω _ => hs ω)

theorem all_failure {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G B : Ω → ℝ)
    (hg : ∀ ω, G ω ≤ 3) (hn : ∀ ω, 0 ≤ B ω) :
    (∫ ω, G ω ∂μ) ≤ (∫ ω, B ω ∂μ) + 3 := by
  simpa using charged_expectation μ G B 3 1 (by norm_num) ∅ MeasurableSet.empty
    (by simp) hg hn (by simp)

theorem comparison_unit {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : Ω → ℕ → ℕ → Fin 1) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : followsModel μ M s₀ 1 1 x a π) (δ : ℝ) (hd : 0 < δ) (hu : δ < 1)
    (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hc : ∀ ω ∈ E, ∀ k < 1,
      envelope (atStage M 1 0) s₀ - RL.BellmanRank.returnAt M 1 (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ≤
        Real.exp 1 * ∑ h ∈ range 1, ∫ p, refinedPrice 1 1 δ (x ω) (a ω) k h p
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) :
    expectedRegret μ M s₀ 1 1 π ≤ (16 * Real.exp 1) * refinedScale 1 1 1 1 δ + δ * (((1 : ℕ):ℝ)*(1 : ℕ)) :=
  refined_comparison μ M s₀ 1 1 x a π hr δ (by decide) (by decide) hd hu E he hb hc

theorem comparison_larger {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 2 4 x a π) (δ : ℝ) (hd : 0 < δ) (hu : δ < 1)
    (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hc : ∀ ω ∈ E, ∀ k < 4,
      envelope (atStage M 2 0) s₀ - RL.BellmanRank.returnAt M 2 (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ≤
        Real.exp 1 * ∑ h ∈ range 2, ∫ p, refinedPrice 2 4 δ (x ω) (a ω) k h p
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) :
    expectedRegret μ M s₀ 2 4 π ≤ (16 * Real.exp 1) * refinedScale 3 2 2 4 δ + δ * (((4 : ℕ):ℝ)*(2 : ℕ)) :=
  refined_comparison μ M s₀ 2 4 x a π hr δ (by decide) (by decide) hd hu E he hb hc

end Tests.RefinedOccupancyCanary
