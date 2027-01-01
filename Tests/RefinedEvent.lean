import BanditRLProof.RL.RefinedEvent

namespace Tests.RefinedEventCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem log_unit (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) :
    refinedLog 1 1 1 1 (δ/2) ≤ 2 * refinedLog 1 1 1 1 δ :=
  half_refined_log 1 1 1 1 δ (by decide) (by decide) (by decide) (by decide) hd hu

theorem log_larger (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) :
    refinedLog 3 2 2 4 (δ/2) ≤ 2 * refinedLog 3 2 2 4 δ :=
  half_refined_log 3 2 2 4 δ (by decide) (by decide) (by decide) (by decide) hd hu

theorem price_unit (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) :
    rowCorrection 1 1 (refinedLog 1 1 1 1 (δ/2)) 0 ≤
      tabularPenalty 1 1 10 (refinedLog 1 1 1 1 δ) 0 :=
  split_remainder 1 1 1 1 δ (by decide) (by decide) (by decide) (by decide) hd hu 0

theorem price_larger (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) :
    rowCorrection 2 3 (refinedLog 3 2 2 4 (δ/2)) 3 ≤
      tabularPenalty 3 2 10 (refinedLog 3 2 2 4 δ) 3 :=
  split_remainder 3 2 2 4 δ (by decide) (by decide) (by decide) (by decide) hd hu 3

theorem event_unit (δ : ℝ) (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 1 × Fin 1 → ℕ → Ω → Fin 1)
    (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < 1, ∀ p i, i < 1 → Measurable (X h p i))
    (hi : ∀ h < 1, ∀ p n, 0 < n → n ≤ 1 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 1, ∀ p i, i < 1 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 1 1 (fun j u i => X j u i ω) x a →
        ∀ k < 1, ∀ π, greedyEpisode 1 1 δ M x a k π →
          envelope (atStage M 1 0) s₀ - RL.BellmanRank.returnAt M 1 π (fun _ => measurable_of_finite _) 0 s₀ ≤
            Real.exp 1 * ∑ h ∈ range 1, ∫ p, refinedPrice 1 1 δ x a k h p
              ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h :=
  refined_event 1 1 δ M s₀ μ X (by decide) (by decide) (by decide) hd hu hm hi hp

theorem event_larger (δ : ℝ) (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin 3 × Fin 2 → ℕ → Ω → Fin 3)
    (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < 2, ∀ p i, i < 4 → Measurable (X h p i))
    (hi : ∀ h < 2, ∀ p n, 0 < n → n ≤ 4 → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < 2, ∀ p i, i < 4 → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows 2 4 (fun j u i => X j u i ω) x a →
        ∀ k < 4, ∀ π, greedyEpisode 2 4 δ M x a k π →
          envelope (atStage M 2 0) s₀ - RL.BellmanRank.returnAt M 2 π (fun _ => measurable_of_finite _) 0 s₀ ≤
            Real.exp 1 * ∑ h ∈ range 2, ∫ p, refinedPrice 2 4 δ x a k h p
              ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h :=
  refined_event 2 4 δ M s₀ μ X (by decide) (by decide) (by decide) hd hu hm hi hp

end Tests.RefinedEventCanary
