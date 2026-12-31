import BanditRLProof.RL.RegretOnRows
import Tests.ExplorationPrice
import Tests.GreedyEpisode
import Tests.RegretComparison

namespace Tests.RegretOnRowsCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ExplorationPriceCanary
open Tests.GreedyEpisodeCanary
open Tests.RegretComparisonCanary

theorem empty_sampled_regret {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 2 → Fin 2)
    (hr : followsModel μ M s₀ 2 2 x a π)
    (X : ℕ → Fin 2 × Fin 2 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 2 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 2 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 2 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 2 2 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 2, greedyEpisode 2 2 (1/2) M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 2 2 π ≤
      (4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (2:ℝ) * tabularLog 2 2 2 2 (1/2)) + (1/2) * ((2:ℝ)*2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    regret_on_rows μ M s₀ 2 2 x a π hr (1/2) (by decide) (by decide) (by norm_num) (by norm_num) X hm hi hp hx hg

theorem repeat_sampled_regret {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 3 5 x a π)
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 3, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 3, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 3, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 3 5 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 5, greedyEpisode 3 5 (1/4) M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 3 5 π ≤
      (4 + 4 * Real.sqrt 2) * (3:ℝ)^2 * 3 * Real.sqrt (2 * (5:ℝ) * tabularLog 3 2 3 5 (1/4)) + (1/4) * ((5:ℝ)*3) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    regret_on_rows μ M s₀ 3 5 x a π hr (1/4) (by decide) (by decide) (by norm_num) (by norm_num) X hm hi hp hx hg

theorem empty_sampled_rewards {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 2 → Fin 2)
    (hr : followsModel μ M s₀ 2 2 x a π)
    (X : ℕ → Fin 2 × Fin 2 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 2 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 2 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 2 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 2 2 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 2, greedyEpisode 2 2 (1/2) M (x ω) (a ω) k (π ω k)) :
    (∫ ω, 2 * envelope (atStage M 2 0) s₀ -
      (∑ k ∈ range 2, ∑ h ∈ range 2, M.r h (x ω k h,a ω k h)) ∂μ) ≤
      min ((2:ℝ)*2) ((4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (2:ℝ) * tabularLog 2 2 2 2 (1/2)) + (1/2) * ((2:ℝ)*2)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    reward_shortfall_on_rows μ M s₀ 2 2 x a π hr (1/2) (by decide) (by decide) (by norm_num) (by norm_num) X hm hi hp hx hg

theorem repeat_sampled_rewards {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 3 5 x a π)
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 3, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 3, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 3, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 3 5 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 5, greedyEpisode 3 5 (1/4) M (x ω) (a ω) k (π ω k)) :
    (∫ ω, 5 * envelope (atStage M 3 0) s₀ -
      (∑ k ∈ range 5, ∑ h ∈ range 3, M.r h (x ω k h,a ω k h)) ∂μ) ≤
      min ((5:ℝ)*3) ((4 + 4 * Real.sqrt 2) * (3:ℝ)^2 * 3 * Real.sqrt (2 * (5:ℝ) * tabularLog 3 2 3 5 (1/4)) + (1/4) * ((5:ℝ)*3)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    reward_shortfall_on_rows μ M s₀ 3 5 x a π hr (1/4) (by decide) (by decide) (by norm_num) (by norm_num) X hm hi hp hx hg

theorem empty_tuning :
    0 < (1 / ((2:ℝ)*2)) ∧ (1 / ((2:ℝ)*2)) < 1 ∧ (1 / ((2:ℝ)*2)) * ((2:ℝ)*2) = 1 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    inverse_failure_budget 2 2 (by decide)

theorem repeat_tuning :
    0 < (1 / ((5:ℝ)*3)) ∧ (1 / ((5:ℝ)*3)) < 1 ∧ (1 / ((5:ℝ)*3)) * ((5:ℝ)*3) = 1 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    inverse_failure_budget 3 5 (by decide)

theorem empty_tuned_cost {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 2 → Fin 2)
    (hr : followsModel μ M s₀ 2 2 x a π)
    (X : ℕ → Fin 2 × Fin 2 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 2 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 2 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 2 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 2 2 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 2, greedyEpisode 2 2 (1 / ((2:ℝ)*2)) M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 2 2 π ≤
      (4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (2:ℝ) * tabularLog 2 2 2 2 (1 / ((2:ℝ)*2))) + 1 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    tuned_regret_on_rows μ M s₀ 2 2 x a π hr (by decide) X hm hi hp hx hg

theorem repeat_tuned_cost {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 3 5 x a π)
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 3, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 3, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 3, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 3 5 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 5, greedyEpisode 3 5 (1 / ((5:ℝ)*3)) M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 3 5 π ≤
      (4 + 4 * Real.sqrt 2) * (3:ℝ)^2 * 3 * Real.sqrt (2 * (5:ℝ) * tabularLog 3 2 3 5 (1 / ((5:ℝ)*3))) + 1 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    tuned_regret_on_rows μ M s₀ 3 5 x a π hr (by decide) X hm hi hp hx hg

end Tests.RegretOnRowsCanary
