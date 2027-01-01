import BanditRLProof.RL.RefinedUCBVI
import Tests.RefinedEvent
import Tests.RefinedCounting
import Tests.RefinedOccupancy

namespace Tests.RefinedUCBVICanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.RefinedEventCanary
open Tests.RefinedCountingCanary
open Tests.RefinedOccupancyCanary

theorem rows_unit {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (x : Ω → ℕ → ℕ → Fin 1) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : followsModel μ M s₀ 1 1 x a π) (δ : ℝ) (hd : 0 < δ) (hu : δ < 1)
    (X : ℕ → Fin 1 × Fin 1 → ℕ → Ω → Fin 1)
    (hm : ∀ h < 1, ∀ p i, i < 1 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 1 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 1 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 1 1 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 1, greedyEpisode 1 1 δ M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 1 1 π ≤
      (16 * Real.exp 1) * refinedScale 1 1 1 1 δ + δ * (((1 : ℕ):ℝ)*(1 : ℕ)) :=
  refined_regret_on_rows μ M s₀ 1 1 x a π hr δ (by decide) (by decide) hd hu X hm hi hp hx hg

theorem rows_larger {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 2 4 x a π) (δ : ℝ) (hd : 0 < δ) (hu : δ < 1)
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 2, ∀ p i, i < 4 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 4 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 4 → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows 2 4 (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < 4, greedyEpisode 2 4 δ M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ 2 4 π ≤
      (16 * Real.exp 1) * refinedScale 3 2 2 4 δ + δ * (((4 : ℕ):ℝ)*(2 : ℕ)) :=
  refined_regret_on_rows μ M s₀ 2 4 x a π hr δ (by decide) (by decide) hd hu X hm hi hp hx hg

theorem table_unit (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (δ : ℝ) (hd : 0 < δ) (hu : δ < 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π)
    (hg : ∀ ω, ∀ k < 1, greedyEpisode 1 1 δ M (x ω) (a ω) k (π ω k)) :
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 1 1 π ≤
      (16 * Real.exp 1) * refinedScale 1 1 1 1 δ + δ * (((1 : ℕ):ℝ)*(1 : ℕ)) :=
  refined_table_regret M s₀ δ (by decide) (by decide) hd hu x a π hr hg

theorem table_larger (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (δ : ℝ) (hd : 0 < δ) (hu : δ < 1)
    (x : ((Fin 2 × (Fin 3 × Fin 2) × Fin 4) → Fin 3) → ℕ → ℕ → Fin 3)
    (a : ((Fin 2 × (Fin 3 × Fin 2) × Fin 4) → Fin 3) → ℕ → ℕ → Fin 2)
    (π : ((Fin 2 × (Fin 3 × Fin 2) × Fin 4) → Fin 3) → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : tableExecution s₀ x a π)
    (hg : ∀ ω, ∀ k < 4, greedyEpisode 2 4 δ M (x ω) (a ω) k (π ω k)) :
    let μ := Measure.pi (fun i : Fin 2 × (Fin 3 × Fin 2) × Fin 4 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 2 4 π ≤
      (16 * Real.exp 1) * refinedScale 3 2 2 4 δ + δ * (((4 : ℕ):ℝ)*(2 : ℕ)) :=
  refined_table_regret M s₀ δ (by decide) (by decide) hd hu x a π hr hg

theorem generated_unit (M : Model (Fin 1) (Fin 1)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ) (s₀ : Fin 1)
    (hq : ∀ k < 1, ∀ i < 1, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 1, ∀ i < 1, ∀ p, ∑ z, q k i p z = 1)
    (hd : 0 < δ) (hu : δ < 1) :
    let D := empiricalPolicy M 1 1 δ q
    let r := fun ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) => recordEpisodes s₀ D ω 1
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 1 1 (fun ω => D (r ω).1 (r ω).2) ≤
      (16 * Real.exp 1) * refinedScale 1 1 1 1 δ + δ * (((1 : ℕ):ℝ)*(1 : ℕ)) :=
  theorem_6_7 M 1 1 δ q s₀ hq ht (by decide) (by decide) hd hu

theorem generated_larger (M : Model (Fin 3) (Fin 2)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ) (s₀ : Fin 3)
    (hq : ∀ k < 4, ∀ i < 2, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 4, ∀ i < 2, ∀ p, ∑ z, q k i p z = 1)
    (hd : 0 < δ) (hu : δ < 1) :
    let D := empiricalPolicy M 2 4 δ q
    let r := fun ω : ((Fin 2 × (Fin 3 × Fin 2) × Fin 4) → Fin 3) => recordEpisodes s₀ D ω 4
    let μ := Measure.pi (fun i : Fin 2 × (Fin 3 × Fin 2) × Fin 4 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 2 4 (fun ω => D (r ω).1 (r ω).2) ≤
      (16 * Real.exp 1) * refinedScale 3 2 2 4 δ + δ * (((4 : ℕ):ℝ)*(2 : ℕ)) :=
  theorem_6_7 M 2 4 δ q s₀ hq ht (by decide) (by decide) hd hu

theorem tuned_two (M : Model (Fin 1) (Fin 1))
    (q : ℕ → ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ) (s₀ : Fin 1)
    (hq : ∀ k < 2, ∀ i < 1, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 2, ∀ i < 1, ∀ p, ∑ z, q k i p z = 1) :
    let D := empiricalPolicy M 1 2 (1 / (((2 : ℕ):ℝ)*(1 : ℕ))) q
    let r := fun ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 2) → Fin 1) => recordEpisodes s₀ D ω 2
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 2 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 1 2 (fun ω => D (r ω).1 (r ω).2) ≤
      (16 * Real.exp 1) * refinedScale 1 1 1 2 (1 / (((2 : ℕ):ℝ)*(1 : ℕ))) + 1 :=
  tuned_ucbvi M 1 2 q s₀ hq ht (by decide)

theorem tuned_larger (M : Model (Fin 3) (Fin 2))
    (q : ℕ → ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ) (s₀ : Fin 3)
    (hq : ∀ k < 4, ∀ i < 2, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 4, ∀ i < 2, ∀ p, ∑ z, q k i p z = 1) :
    let D := empiricalPolicy M 2 4 (1 / (((4 : ℕ):ℝ)*(2 : ℕ))) q
    let r := fun ω : ((Fin 2 × (Fin 3 × Fin 2) × Fin 4) → Fin 3) => recordEpisodes s₀ D ω 4
    let μ := Measure.pi (fun i : Fin 2 × (Fin 3 × Fin 2) × Fin 4 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 2 4 (fun ω => D (r ω).1 (r ω).2) ≤
      (16 * Real.exp 1) * refinedScale 3 2 2 4 (1 / (((4 : ℕ):ℝ)*(2 : ℕ))) + 1 :=
  tuned_ucbvi M 2 4 q s₀ hq ht (by decide)

end Tests.RefinedUCBVICanary
