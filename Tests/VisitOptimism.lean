import BanditRLProof.RL.VisitOptimism
import Tests.ValueDeviation
import Tests.ValueUniformity
import Tests.ModelAccuracy

namespace Tests.VisitOptimismCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ValueDeviationCanary
open Tests.ValueUniformityCanary
open Tests.ModelAccuracyCanary

theorem initial_span_bound (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (q v : Fin 2 → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (hv : ∀ z, v z ∈ Set.Icc 0 (2:ℝ)) :
    |(∑ z, q z * v z) - ∫ z, v z ∂ν| ≤ 2 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    probability_span ν q v 2 hq ht hv

theorem later_span_bound (ν : Measure (Fin 3)) [IsProbabilityMeasure ν]
    (q v : Fin 3 → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (hv : ∀ z, v z ∈ Set.Icc 0 (4:ℝ)) :
    |(∑ z, q z * v z) - ∫ z, v z ∂ν| ≤ 4 := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    probability_span ν q v 4 hq ht hv

theorem initial_adapted_radius (M : Model (Fin 2) (Fin 1))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 1) (ha : modelAccuracy 2 3 (1/2) M x a)
    (p : Fin 2 × Fin 1) (q v : Fin 2 → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (hv : ∀ z, v z ∈ Set.Icc 0 (2:ℝ)) :
    |(∑ z, stageModel x a 0 0 p q z * v z) - ∫ z, v z ∂M.P 0 p| ≤
      2 * Real.sqrt 2 * 2 * Real.sqrt (2 * tabularLog 2 1 2 3 (1/2) / ((stageVisits x a 0 0 p:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    adaptive_estimate (S := 2) (A := 1) 2 3 (1/2) M x a ha (by decide) (by norm_num) (by norm_num) 0 0 (by decide) (by decide) p q v hq ht hv

theorem later_adapted_radius (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (ha : modelAccuracy 4 7 (1/8) M x a)
    (p : Fin 3 × Fin 2) (q v : Fin 3 → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1)
    (hv : ∀ z, v z ∈ Set.Icc 0 (4:ℝ)) :
    |(∑ z, stageModel x a 2 5 p q z * v z) - ∫ z, v z ∂M.P 2 p| ≤
      2 * Real.sqrt 2 * 4 * Real.sqrt (3 * tabularLog 3 2 4 7 (1/8) / ((stageVisits x a 2 5 p:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    adaptive_estimate (S := 3) (A := 2) 4 7 (1/8) M x a ha (by decide) (by norm_num) (by norm_num) 2 5 (by decide) (by decide) p q v hq ht hv

theorem initial_planned_interval (M : Model (Fin 2) (Fin 1))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 1)
    (q : ℕ → Fin 2 × Fin 1 → Fin 2 → ℝ)
    (hq : ∀ i < 2, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 2, ∀ p, ∑ z, q i p z = 1) (z : Fin 2) :
    let L := tabularLog 2 1 2 3 (1/2)
    let N := fun i p => stageVisits x a (2-(i+1)) 0 p
    let P := fun i p => stageModel x a (2-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 2 (2-(i+1)) L (N i p)
    calendarValue M 2 b P 0 z ∈ Set.Icc 0 (2:ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    planned_range (S := 2) (A := 1) 2 3 (1/2) M x a 0 q hq ht 0 z

theorem later_planned_interval (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 4, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 4, ∀ p, ∑ z, q i p z = 1) (z : Fin 3) :
    let L := tabularLog 3 2 4 7 (1/8)
    let N := fun i p => stageVisits x a (4-(i+1)) 5 p
    let P := fun i p => stageModel x a (4-(i+1)) 5 p (q i p)
    let b := fun i p => tabularBonus 4 (4-(i+1)) L (N i p)
    calendarValue M 4 b P 2 z ∈ Set.Icc 0 (4:ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    planned_range (S := 3) (A := 2) 4 7 (1/8) M x a 5 q hq ht 2 z

theorem initial_certified_plan (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 3 (fun j u i => X j u i ω) x a →
        modelAccuracy 2 3 (1/2) M x a ∧
        ∀ k < 3, ∀ q : ℕ → Fin 2 × Fin 1 → Fin 2 → ℝ,
        (∀ i < 2, ∀ p z, 0 ≤ q i p z) → (∀ i < 2, ∀ p, ∑ z, q i p z = 1) →
        let L := tabularLog 2 1 2 3 (1/2)
        let N := fun i p => stageVisits x a (2-(i+1)) k p
        let P := fun i p => stageModel x a (2-(i+1)) k p (q i p)
        let b := fun i p => tabularBonus 2 (2-(i+1)) L (N i p)
        (∀ h ≤ 2, ∀ s, envelope (atStage M 2 h) s ≤ calendarValue M 2 b P h s) ∧
        ∀ h < 2, ∀ p,
          |(∑ z, P (2-(h+1)) p z * calendarValue M 2 b P (h+1) z) -
            ∫ z, calendarValue M 2 b P (h+1) z ∂M.P h p| ≤
            2 * Real.sqrt 2 * 2 * Real.sqrt (2 * L / ((stageVisits x a h k p:ℝ)+1)) := by
  exact optimism_and_prediction (S := 2) (A := 1) 2 3 (1/2) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem later_certified_plan (M : Model (Fin 3) (Fin 2))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 4, ∀ p i, i < 7 → Measurable (X h p i))
    (hi : ∀ h < 4, ∀ p n, 0 < n → n ≤ 7 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 4, ∀ p i, i < 7 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 4 7 (fun j u i => X j u i ω) x a →
        modelAccuracy 4 7 (1/8) M x a ∧
        ∀ k < 7, ∀ q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ,
        (∀ i < 4, ∀ p z, 0 ≤ q i p z) → (∀ i < 4, ∀ p, ∑ z, q i p z = 1) →
        let L := tabularLog 3 2 4 7 (1/8)
        let N := fun i p => stageVisits x a (4-(i+1)) k p
        let P := fun i p => stageModel x a (4-(i+1)) k p (q i p)
        let b := fun i p => tabularBonus 4 (4-(i+1)) L (N i p)
        (∀ h ≤ 4, ∀ s, envelope (atStage M 4 h) s ≤ calendarValue M 4 b P h s) ∧
        ∀ h < 4, ∀ p,
          |(∑ z, P (4-(h+1)) p z * calendarValue M 4 b P (h+1) z) -
            ∫ z, calendarValue M 4 b P (h+1) z ∂M.P h p| ≤
            2 * Real.sqrt 2 * 4 * Real.sqrt (3 * L / ((stageVisits x a h k p:ℝ)+1)) := by
  exact optimism_and_prediction (S := 3) (A := 2) 4 7 (1/8) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

end Tests.VisitOptimismCanary
