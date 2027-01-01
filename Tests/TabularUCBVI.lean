import BanditRLProof.RL.TabularUCBVI
import Tests.EmpiricalPolicy
import Tests.EpisodeLog
import Tests.GeneratedExecution

namespace Tests.TabularUCBVICanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.EmpiricalPolicyCanary
open Tests.EpisodeLogCanary
open Tests.GeneratedExecutionCanary

theorem first_law_query (M : Model (Fin 1) (Fin 1)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ) (s₀ : Fin 1)
    (hq : ∀ k < 1, ∀ i < 1, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 1, ∀ i < 1, ∀ p, ∑ z, q k i p z = 1) :
    let D := empiricalPolicy M 1 1 δ q
    let r := fun ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) => recordEpisodes s₀ D ω 1
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    tableExecution s₀ (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) ∧
    followsModel μ M s₀ 1 1 (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) ∧
    (∀ ω, ∀ k < 1, greedyEpisode 1 1 δ M (r ω).1 (r ω).2 k (D (r ω).1 (r ω).2 k)) := by
  exact generated_ucbvi M 1 1 δ q s₀ hq ht

theorem later_law_query (M : Model (Fin 2) (Fin 2)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 2 × Fin 2 → Fin 2 → ℝ) (s₀ : Fin 2)
    (hq : ∀ k < 3, ∀ i < 2, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 3, ∀ i < 2, ∀ p, ∑ z, q k i p z = 1) :
    let D := empiricalPolicy M 2 3 δ q
    let r := fun ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2) => recordEpisodes s₀ D ω 3
    let μ := Measure.pi (fun i : Fin 2 × (Fin 2 × Fin 2) × Fin 3 => M.P i.1.val i.2.1)
    tableExecution s₀ (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) ∧
    followsModel μ M s₀ 2 3 (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) ∧
    (∀ ω, ∀ k < 3, greedyEpisode 2 3 δ M (r ω).1 (r ω).2 k (D (r ω).1 (r ω).2 k)) := by
  exact generated_ucbvi M 2 3 δ q s₀ hq ht

theorem first_bound_query (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    (δ : ℝ) (hH : 0 < 1) (hK : 0 < 1) (hd : 0 < δ) (hu : δ < 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π)
    (hg : ∀ ω, ∀ k < 1, greedyEpisode 1 1 δ M (x ω) (a ω) k (π ω k)) :
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 1 1 π ≤
      (4 + 4 * Real.sqrt 2) * (1:ℝ)^2 * 1 * Real.sqrt (1 * (1:ℝ) * tabularLog 1 1 1 1 δ) + δ * ((1:ℝ)*1) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using greedy_table_regret M s₀ δ hH hK hd hu x a π hr hg

theorem later_bound_query (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (δ : ℝ) (hH : 0 < 2) (hK : 0 < 3) (hd : 0 < δ) (hu : δ < 1)
    (x : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2) → ℕ → ℕ → Fin 2)
    (π : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 2)
    (hr : tableExecution s₀ x a π)
    (hg : ∀ ω, ∀ k < 3, greedyEpisode 2 3 δ M (x ω) (a ω) k (π ω k)) :
    let μ := Measure.pi (fun i : Fin 2 × (Fin 2 × Fin 2) × Fin 3 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 2 3 π ≤
      (4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (3:ℝ) * tabularLog 2 2 2 3 δ) + δ * ((3:ℝ)*2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using greedy_table_regret M s₀ δ hH hK hd hu x a π hr hg

theorem first_empty_query (M : Model (Fin 1) (Fin 1)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ) (s₀ : Fin 1)
    (hq : ∀ k < 1, ∀ i < 1, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 1, ∀ i < 1, ∀ p, ∑ z, q k i p z = 1)
    (hH : 0 < 1) (hK : 0 < 1) (hd : 0 < δ) (hu : δ < 1) :
    let D := empiricalPolicy M 1 1 δ q
    let r := fun ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) => recordEpisodes s₀ D ω 1
    let μ := Measure.pi (fun i : Fin 1 × (Fin 1 × Fin 1) × Fin 1 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 1 1 (fun ω => D (r ω).1 (r ω).2) ≤
      (4 + 4 * Real.sqrt 2) * (1:ℝ)^2 * 1 * Real.sqrt (1 * (1:ℝ) * tabularLog 1 1 1 1 δ) + δ * ((1:ℝ)*1) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using ucbvi_from_empty M 1 1 δ q s₀ hq ht hH hK hd hu

theorem later_empty_query (M : Model (Fin 2) (Fin 2)) (δ : ℝ)
    (q : ℕ → ℕ → Fin 2 × Fin 2 → Fin 2 → ℝ) (s₀ : Fin 2)
    (hq : ∀ k < 3, ∀ i < 2, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < 3, ∀ i < 2, ∀ p, ∑ z, q k i p z = 1)
    (hH : 0 < 2) (hK : 0 < 3) (hd : 0 < δ) (hu : δ < 1) :
    let D := empiricalPolicy M 2 3 δ q
    let r := fun ω : ((Fin 2 × (Fin 2 × Fin 2) × Fin 3) → Fin 2) => recordEpisodes s₀ D ω 3
    let μ := Measure.pi (fun i : Fin 2 × (Fin 2 × Fin 2) × Fin 3 => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ 2 3 (fun ω => D (r ω).1 (r ω).2) ≤
      (4 + 4 * Real.sqrt 2) * (2:ℝ)^2 * 2 * Real.sqrt (2 * (3:ℝ) * tabularLog 2 2 2 3 δ) + δ * ((3:ℝ)*2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using ucbvi_from_empty M 2 3 δ q s₀ hq ht hH hK hd hu

end Tests.TabularUCBVICanary
