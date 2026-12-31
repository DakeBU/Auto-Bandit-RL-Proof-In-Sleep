import BanditRLProof.RL.VisitConcentration
import Tests.VisitPrefix
import Tests.VisitDeviation
import Tests.VisitUniformity

namespace Tests.VisitConcentrationCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.VisitPrefixCanary
open Tests.VisitDeviationCanary
open Tests.VisitUniformityCanary

theorem first_transfer (M : Model (Fin 2) (Fin 1))
    (R : ℕ → Fin 2 × Fin 1 → ℕ → Fin 2) (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 1)
    (hr : readsRows 1 3 R x a)
    (p : Fin 2 × Fin 1) (hn : 0 < stageVisits x a 0 1 p) (q : Fin 2 → ℝ)
    (he : ∀ h < 1, ∀ n, 0 < n → n ≤ 3 →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (R h p) n z|) ≤
          visitRadius 2 (tabularLog 2 1 1 3 (1/2)) n) :
    (∑ z, |(M.P 0 p).real {z} - stageModel x a 0 1 p q z|) ≤
      visitRadius 2 (tabularLog 2 1 1 3 (1/2)) (stageVisits x a 0 1 p) :=
  observed_row_bound 1 3 (1/2) M R x a hr 0 1 (by decide) (by decide) p hn q he

theorem later_transfer (M : Model (Fin 2) (Fin 1))
    (R : ℕ → Fin 2 × Fin 1 → ℕ → Fin 2) (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 1)
    (hr : readsRows 1 3 R x a)
    (p : Fin 2 × Fin 1) (hn : 0 < stageVisits x a 0 2 p) (q : Fin 2 → ℝ)
    (he : ∀ h < 1, ∀ n, 0 < n → n ≤ 3 →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (R h p) n z|) ≤
          visitRadius 2 (tabularLog 2 1 1 3 (1/2)) n) :
    (∑ z, |(M.P 0 p).real {z} - stageModel x a 0 2 p q z|) ≤
      visitRadius 2 (tabularLog 2 1 1 3 (1/2)) (stageVisits x a 0 2 p) :=
  observed_row_bound 1 3 (1/2) M R x a hr 0 2 (by decide) (by decide) p hn q he

theorem small_uniform (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 1, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 1 3 (fun j u i => X j u i ω) x a →
      ∀ h < 1, ∀ k < 3, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin 2 → ℝ,
        (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius 2 (tabularLog 2 1 1 3 (1/2)) (stageVisits x a h k p) :=
  uniform_row_event (S := 2) (A := 1) 1 3 (1/2) M μ X
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem later_uniform (M : Model (Fin 3) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 1 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 2, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 5 (fun j u i => X j u i ω) x a →
      ∀ h < 2, ∀ k < 5, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin 3 → ℝ,
        (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius 3 (tabularLog 3 1 2 5 (1/8)) (stageVisits x a h k p) :=
  uniform_row_event (S := 3) (A := 1) 2 5 (1/8) M μ X
    (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem small_functionals (M : Model (Fin 2) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 2 × Fin 1 → ℕ → Ω → Fin 2)
    (hm : ∀ h < 1, ∀ p i, i < 3 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 3 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 3 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/2)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 1 3 (fun j u i => X j u i ω) x a →
      ∀ h < 1, ∀ k < 3, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin 2 → ℝ,
        (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius 2 (tabularLog 2 1 1 3 (1/2)) (stageVisits x a h k p) ∧
        ∀ v : Fin 2 → ℝ, (∀ z, v z ∈ Set.Icc 0 (1:ℝ)) →
          |(∑ z, stageModel x a h k p q z * v z) - ∫ z, v z ∂M.P h p| ≤
            (1:ℝ) * visitRadius 2 (tabularLog 2 1 1 3 (1/2)) (stageVisits x a h k p) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    lemma_6_2 (S := 2) (A := 1) 1 3 (1/2) M μ X
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

theorem later_functionals (M : Model (Fin 3) (Fin 1))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 1 → ℕ → Ω → Fin 3)
    (hm : ∀ h < 2, ∀ p i, i < 5 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 5 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 5 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (1/8)/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 5 (fun j u i => X j u i ω) x a →
      ∀ h < 2, ∀ k < 5, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin 3 → ℝ,
        (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius 3 (tabularLog 3 1 2 5 (1/8)) (stageVisits x a h k p) ∧
        ∀ v : Fin 3 → ℝ, (∀ z, v z ∈ Set.Icc 0 (2:ℝ)) →
          |(∑ z, stageModel x a h k p q z * v z) - ∫ z, v z ∂M.P h p| ≤
            (2:ℝ) * visitRadius 3 (tabularLog 3 1 2 5 (1/8)) (stageVisits x a h k p) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    lemma_6_2 (S := 3) (A := 1) 2 5 (1/8) M μ X
      (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hm hi hp

end Tests.VisitConcentrationCanary
