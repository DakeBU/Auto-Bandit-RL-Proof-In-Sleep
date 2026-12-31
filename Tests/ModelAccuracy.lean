import BanditRLProof.RL.ModelAccuracy
import Tests.ValueDeviation
import Tests.ValueUniformity

namespace Tests.ModelAccuracyCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ValueDeviationCanary
open Tests.ValueUniformityCanary

theorem initial_joined_date (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 3 (fun j u i => X j u i ω) x a →
        modelAccuracy 2 3 (1/2) M x a := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    model_event (S := 2) (A := 1) 2 3 (1/2) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem later_joined_date (M : Model (Fin 3) (Fin 2))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 4, ∀ p i, i < 7 → Measurable (X h p i))
    (hi : ∀ h < 4, ∀ p n, 0 < n → n ≤ 7 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 4, ∀ p i, i < 7 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 4 7 (fun j u i => X j u i ω) x a →
        modelAccuracy 4 7 (1/8) M x a := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    model_event (S := 3) (A := 2) 4 7 (1/8) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem initial_remaining_date (M : Model (Fin 2) (Fin 1))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 1) (ha : modelAccuracy 2 3 (1/2) M x a)
      (q : ℕ → Fin 2 × Fin 1 → Fin 2 → ℝ) :
    let L := tabularLog 2 1 2 3 (1/2)
    let N := fun i p => stageVisits x a (2-(i+1)) 0 p
    let P := fun i p => stageModel x a (2-(i+1)) 0 p (q i p)
    ∀ i < 2, ∀ p, 0 < N i p →
      |(∑ z, P i p z * envelope (bell (reverseData M 2) i) z) -
        ∫ z, envelope (bell (reverseData M 2) i) z ∂(reverseData M 2).P i p| ≤
        2 * Real.sqrt (L / (N i p : ℝ)) := by
  exact backward_estimate (S := 2) (A := 1) 2 3 (1/2) M x a ha 0 (by decide) q

theorem later_remaining_date (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (ha : modelAccuracy 4 7 (1/8) M x a)
      (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ) :
    let L := tabularLog 3 2 4 7 (1/8)
    let N := fun i p => stageVisits x a (4-(i+1)) 5 p
    let P := fun i p => stageModel x a (4-(i+1)) 5 p (q i p)
    ∀ i < 4, ∀ p, 0 < N i p →
      |(∑ z, P i p z * envelope (bell (reverseData M 4) i) z) -
        ∫ z, envelope (bell (reverseData M 4) i) z ∂(reverseData M 4).P i p| ≤
        4 * Real.sqrt (L / (N i p : ℝ)) := by
  exact backward_estimate (S := 3) (A := 2) 4 7 (1/8) M x a ha 5 (by decide) q

theorem initial_all_optimistic (M : Model (Fin 2) (Fin 1))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 1) (ha : modelAccuracy 2 3 (1/2) M x a)
    (q : ℕ → Fin 2 × Fin 1 → Fin 2 → ℝ)
    (hq : ∀ i < 2, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 2, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 2 1 2 3 (1/2)
    let N := fun i p => stageVisits x a (2-(i+1)) 0 p
    let P := fun i p => stageModel x a (2-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 2 (2-(i+1)) L (N i p)
    ∀ h ≤ 2, ∀ s, envelope (atStage M 2 h) s ≤ calendarValue M 2 b P h s := by
  exact calendar_optimism (S := 2) (A := 1) 2 3 (1/2) M x a ha 0 (by decide) (by decide) (by norm_num) (by norm_num) q hq ht

theorem later_all_optimistic (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (ha : modelAccuracy 4 7 (1/8) M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 4, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 4, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 3 2 4 7 (1/8)
    let N := fun i p => stageVisits x a (4-(i+1)) 5 p
    let P := fun i p => stageModel x a (4-(i+1)) 5 p (q i p)
    let b := fun i p => tabularBonus 4 (4-(i+1)) L (N i p)
    ∀ h ≤ 4, ∀ s, envelope (atStage M 4 h) s ≤ calendarValue M 4 b P h s := by
  exact calendar_optimism (S := 3) (A := 2) 4 7 (1/8) M x a ha 5 (by decide) (by decide) (by norm_num) (by norm_num) q hq ht

end Tests.ModelAccuracyCanary
