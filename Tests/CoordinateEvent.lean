import BanditRLProof.RL.CoordinateEvent
import Tests.HitDeviation

namespace Tests.CoordinateEventCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration BanditRLProof.RL.TabularExploration
open Tests.HitDeviationCanary

theorem small_budget_case (δ : ℝ) (hd : 0 < δ) (hu : δ < 1) :
    let d := δ / ((1:ℝ)^2 * 1 * 1 * 1)
    0 < d ∧ d < 1 ∧ Real.log (2/d) = refinedLog 1 1 1 1 δ ∧ Real.log 2 ≤ refinedLog 1 1 1 1 δ := by
  simpa only [Nat.cast_one] using refined_budget 1 1 1 1 δ (by decide) (by decide) (by decide) (by decide) hd hu

theorem large_budget_case (δ : ℝ) (hd : 0 < δ) (hu : δ < 1) :
    let d := δ / ((2:ℝ)^2 * 3 * 4 * 5)
    0 < d ∧ d < 1 ∧ Real.log (2/d) = refinedLog 2 3 4 5 δ ∧ Real.log 2 ≤ refinedLog 2 3 4 5 δ := by
  exact refined_budget 2 3 4 5 δ (by decide) (by decide) (by decide) (by decide) hd hu

theorem small_event_case (δ : ℝ) (M : Model (Fin 1) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 1 × Fin 1 → ℕ → Ω → Fin 1) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < 1, ∀ p i, i < 1 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 1 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 1 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < 1, ∀ p, ∀ n, 0 < n → n ≤ 1 → ∀ z,
        |streamWeight (fun i => X h p i ω) n z - (M.P h p).real {z}| ≤
          coordinateRadius ((M.P h p).real {z}) (refinedLog 1 1 1 1 δ) n := by
  exact all_coordinates 1 1 δ M μ X (by decide) (by decide) (by decide) (by decide) hd hu hm hi hp

theorem large_event_case (δ : ℝ) (M : Model (Fin 2) (Fin 3))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 3 → ℕ → Ω → Fin 2) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < 4, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 4, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 4, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < 4, ∀ p, ∀ n, 0 < n → n ≤ 5 → ∀ z,
        |streamWeight (fun i => X h p i ω) n z - (M.P h p).real {z}| ≤
          coordinateRadius ((M.P h p).real {z}) (refinedLog 2 3 4 5 δ) n := by
  exact all_coordinates 4 5 δ M μ X (by decide) (by decide) (by decide) (by decide) hd hu hm hi hp

theorem small_fallback_case (ν : Measure (Fin 1)) [IsProbabilityMeasure ν]
    (q : Fin 1 → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1) (L : ℝ)
    (hl : Real.log 2 ≤ L) :
    |q (0 : Fin 1) - ν.real {(0 : Fin 1)}| ≤ coordinateRadius (ν.real {(0 : Fin 1)}) L 0 := by
  exact empty_coordinate ν q hq ht L hl 0

theorem large_fallback_case (ν : Measure (Fin 2)) [IsProbabilityMeasure ν]
    (q : Fin 2 → ℝ) (hq : ∀ z, 0 ≤ q z) (ht : ∑ z, q z = 1) (L : ℝ)
    (hl : Real.log 2 ≤ L) :
    |q (1 : Fin 2) - ν.real {(1 : Fin 2)}| ≤ coordinateRadius (ν.real {(1 : Fin 2)}) L 0 := by
  exact empty_coordinate ν q hq ht L hl 1

theorem small_estimate_case (δ : ℝ) (M : Model (Fin 1) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 1 × Fin 1 → ℕ → Ω → Fin 1) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < 1, ∀ p i, i < 1 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 1 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 1 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 1 1 (fun j u i => X j u i ω) x a →
      ∀ h < 1, ∀ k < 1, ∀ p, ∀ q : Fin 1 → ℝ, (∀ z, 0 ≤ q z) → ∑ z, q z = 1 →
      ∀ z, |stageModel x a h k p q z - (M.P h p).real {z}| ≤
        coordinateRadius ((M.P h p).real {z}) (refinedLog 1 1 1 1 δ) (stageVisits x a h k p) := by
  exact lemma_6_8 1 1 δ M μ X (by decide) (by decide) (by decide) (by decide) hd hu hm hi hp

theorem large_estimate_case (δ : ℝ) (M : Model (Fin 2) (Fin 3))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 3 → ℕ → Ω → Fin 2) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < 4, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 4, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 4, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 4 5 (fun j u i => X j u i ω) x a →
      ∀ h < 4, ∀ k < 5, ∀ p, ∀ q : Fin 2 → ℝ, (∀ z, 0 ≤ q z) → ∑ z, q z = 1 →
      ∀ z, |stageModel x a h k p q z - (M.P h p).real {z}| ≤
        coordinateRadius ((M.P h p).real {z}) (refinedLog 2 3 4 5 δ) (stageVisits x a h k p) := by
  exact lemma_6_8 4 5 δ M μ X (by decide) (by decide) (by decide) (by decide) hd hu hm hi hp

end Tests.CoordinateEventCanary
