import BanditRLProof.RL.ValueUniformity
import Tests.ValueDeviation

namespace Tests.ValueUniformityCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ValueDeviationCanary

theorem initial_true_date (M : Model (Fin 2) (Fin 1)) (z : Fin 2) :
    trueContinuation M 2 0 z ∈ Set.Icc 0 (2:ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    continuation_range M 2 0 z

theorem later_true_date (M : Model (Fin 3) (Fin 2)) (z : Fin 3) :
    trueContinuation M 4 2 z ∈ Set.Icc 0 (4:ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    continuation_range M 4 2 z

theorem initial_all_dates (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p)
    (f : ℕ → Fin 2 → ℝ) (hf : ∀ h < 2, ∀ z, f h z ∈ Set.Icc 0 (2:ℝ)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < 2, ∀ p, ∀ n, 0 < n → n ≤ 3 →
        |(∑ z, streamWeight (fun i => X h p i ω) n z * f h z) - ∫ z, f h z ∂M.P h p| ≤
          valueRadius 2 (tabularLog 2 1 2 3 (1/2)) n := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    uniform_fixed_prefixes (S := 2) (A := 1) 2 3 (1/2) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp f hf

theorem later_all_dates (M : Model (Fin 3) (Fin 2))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 4, ∀ p i, i < 7 → Measurable (X h p i))
    (hi : ∀ h < 4, ∀ p n, 0 < n → n ≤ 7 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 4, ∀ p i, i < 7 → μ.map (X h p i) = M.P h p)
    (f : ℕ → Fin 3 → ℝ) (hf : ∀ h < 4, ∀ z, f h z ∈ Set.Icc 0 (4:ℝ)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < 4, ∀ p, ∀ n, 0 < n → n ≤ 7 →
        |(∑ z, streamWeight (fun i => X h p i ω) n z * f h z) - ∫ z, f h z ∂M.P h p| ≤
          valueRadius 4 (tabularLog 3 2 4 7 (1/8)) n := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    uniform_fixed_prefixes (S := 3) (A := 2) 4 7 (1/8) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp f hf

theorem initial_sharp_date (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 2, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 3 (fun j u i => X j u i ω) x a →
      ∀ h < 2, ∀ k < 3, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin 2 → ℝ,
        |(∑ z, stageModel x a h k p q z * trueContinuation M 2 h z) -
          ∫ z, trueContinuation M 2 h z ∂M.P h p| ≤
          valueRadius 2 (tabularLog 2 1 2 3 (1/2)) (stageVisits x a h k p) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    lemma_6_3 (S := 2) (A := 1) 2 3 (1/2) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem later_sharp_date (M : Model (Fin 3) (Fin 2))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 4, ∀ p i, i < 7 → Measurable (X h p i))
    (hi : ∀ h < 4, ∀ p n, 0 < n → n ≤ 7 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 4, ∀ p i, i < 7 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 4 7 (fun j u i => X j u i ω) x a →
      ∀ h < 4, ∀ k < 7, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin 3 → ℝ,
        |(∑ z, stageModel x a h k p q z * trueContinuation M 4 h z) -
          ∫ z, trueContinuation M 4 h z ∂M.P h p| ≤
          valueRadius 4 (tabularLog 3 2 4 7 (1/8)) (stageVisits x a h k p) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    lemma_6_3 (S := 3) (A := 2) 4 7 (1/8) M μ X (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

end Tests.ValueUniformityCanary
