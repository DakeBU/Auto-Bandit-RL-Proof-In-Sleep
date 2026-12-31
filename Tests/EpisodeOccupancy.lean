import BanditRLProof.RL.EpisodeOccupancy
import Tests.EpisodeHistory

namespace Tests.EpisodeOccupancyCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.EpisodeHistoryCanary

theorem start_pair_test {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π)
    (f : Ω → Fin 2 × Fin 1 → ℝ) (hf : knownBefore 2 0 x a π f) :
    (∫ ω, f ω (x ω 0 0,a ω 0 0) ∂μ) =
      ∫ ω, ∫ p, f ω p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 0) 0 ∂μ := by
  exact pair_occupancy μ M s₀ 2 3 x a π hr 0 0 (by decide) (by decide) f hf

theorem mid_pair_test {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π)
    (f : Ω → Fin 3 × Fin 2 → ℝ) (hf : knownBefore 4 5 x a π f) :
    (∫ ω, f ω (x ω 5 2,a ω 5 2) ∂μ) =
      ∫ ω, ∫ p, f ω p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 5) 2 ∂μ := by
  exact pair_occupancy μ M s₀ 4 7 x a π hr 5 2 (by decide) (by decide) f hf

theorem start_known_counts {Ω : Type*}
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1) :
    knownBefore 2 0 x a π (fun ω p => stageVisits (x ω) (a ω) 0 0 p) := by
  exact visits_known 2 0 0 x a π (by decide)

theorem mid_known_counts {Ω : Type*}
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2) :
    knownBefore 4 5 x a π (fun ω p => stageVisits (x ω) (a ω) 2 5 p) := by
  exact visits_known 4 5 2 x a π (by decide)

theorem start_price_transfer {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π) :
    (∫ ω, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) 0 0 p : ℝ) + 1)
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 0) 0 ∂μ) =
      ∫ ω, 1 / Real.sqrt ((stageVisits (x ω) (a ω) 0 0 (x ω 0 0,a ω 0 0) : ℝ) + 1) ∂μ := by
  exact occupancy_price μ M s₀ 2 3 x a π hr 0 0 (by decide) (by decide)

theorem mid_price_transfer {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π) :
    (∫ ω, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) 2 5 p : ℝ) + 1)
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 5) 2 ∂μ) =
      ∫ ω, 1 / Real.sqrt ((stageVisits (x ω) (a ω) 2 5 (x ω 5 2,a ω 5 2) : ℝ) + 1) ∂μ := by
  exact occupancy_price μ M s₀ 4 7 x a π hr 5 2 (by decide) (by decide)

theorem start_total_visits {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π) :
    (∫ ω, ∑ k ∈ range 3, (∑ h ∈ range 2, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) ∂μ) ≤
      2 * 2 * Real.sqrt ((2:ℝ)*1*3) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    expected_visit_cost μ M s₀ 2 3 x a π hr

theorem mid_total_visits {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π) :
    (∫ ω, ∑ k ∈ range 7, (∑ h ∈ range 4, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) ∂μ) ≤
      2 * 4 * Real.sqrt ((3:ℝ)*2*7) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    expected_visit_cost μ M s₀ 4 7 x a π hr

end Tests.EpisodeOccupancyCanary
