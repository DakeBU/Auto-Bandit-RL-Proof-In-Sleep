import BanditRLProof.RL.RegretComparison
import Tests.ExplorationPrice
import Tests.GreedyEpisode

namespace Tests.RegretComparisonCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ExplorationPriceCanary
open Tests.GreedyEpisodeCanary

theorem empty_common_comparison (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 2 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 2 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 2 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 2 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 2 (fun j u i => X j u i ω) x a →
        ∀ k < 2, ∀ π, greedyEpisode 2 2 (1/2) M x a k π →
        envelope (atStage M 2 0) s₀ - RL.BellmanRank.returnAt M 2 π (fun _ => measurable_of_finite _) 0 s₀ ≤
          visitCoefficient 2 2 (tabularLog 2 2 2 2 (1/2)) * episodePrice 2 M s₀ x a k π := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    simultaneous_comparison 2 2 (1/2) M s₀ μ X (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem repeat_common_comparison (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 3, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 3, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 3, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/4) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 3 5 (fun j u i => X j u i ω) x a →
        ∀ k < 5, ∀ π, greedyEpisode 3 5 (1/4) M x a k π →
        envelope (atStage M 3 0) s₀ - RL.BellmanRank.returnAt M 3 π (fun _ => measurable_of_finite _) 0 s₀ ≤
          visitCoefficient 3 3 (tabularLog 3 2 3 5 (1/4)) * episodePrice 3 M s₀ x a k π := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    simultaneous_comparison 3 5 (1/4) M s₀ μ X (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem empty_total_cost :
    visitCoefficient 2 2 1 * (2 * 2 * Real.sqrt ((2:ℝ)*2*2)) =
      (4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (2:ℝ) * 1) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    price_rate_identity 2 2 2 2 1 (by norm_num)

theorem repeat_total_cost :
    visitCoefficient 3 3 5 * (2 * 3 * Real.sqrt ((3:ℝ)*2*5)) =
      (4 + 4 * Real.sqrt 2) * (3:ℝ)^2 * 3 * Real.sqrt (2 * (5:ℝ) * 5) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    price_rate_identity 3 2 3 5 5 (by norm_num)

theorem empty_event_regret {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 2 → Fin 2)
    (hr : followsModel μ M s₀ 2 2 x a π)
    (E : Set Ω) (hE : MeasurableSet E) (hb : 1 - (1/2) ≤ μ.real E)
    (he : ∀ ω ∈ E, ∀ k < 2,
      envelope (atStage M 2 0) s₀ - RL.BellmanRank.returnAt M 2 (π ω k)
        (fun _ => measurable_of_finite _) 0 s₀ ≤
      visitCoefficient 2 2 (tabularLog 2 2 2 2 (1/2)) * episodePrice 2 M s₀ (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 2 2 π ≤
      (4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (2:ℝ) * tabularLog 2 2 2 2 (1/2)) + (1/2) * ((2:ℝ)*2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    regret_from_comparison μ M s₀ 2 2 x a π hr (1/2) (by decide) (by decide) (by norm_num) (by norm_num) E hE hb he

theorem repeat_event_regret {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 3 5 x a π)
    (E : Set Ω) (hE : MeasurableSet E) (hb : 1 - (1/4) ≤ μ.real E)
    (he : ∀ ω ∈ E, ∀ k < 5,
      envelope (atStage M 3 0) s₀ - RL.BellmanRank.returnAt M 3 (π ω k)
        (fun _ => measurable_of_finite _) 0 s₀ ≤
      visitCoefficient 3 3 (tabularLog 3 2 3 5 (1/4)) * episodePrice 3 M s₀ (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 3 5 π ≤
      (4 + 4 * Real.sqrt 2) * (3:ℝ)^2 * 3 * Real.sqrt (2 * (5:ℝ) * tabularLog 3 2 3 5 (1/4)) + (1/4) * ((5:ℝ)*3) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    regret_from_comparison μ M s₀ 3 5 x a π hr (1/4) (by decide) (by decide) (by norm_num) (by norm_num) E hE hb he

end Tests.RegretComparisonCanary
