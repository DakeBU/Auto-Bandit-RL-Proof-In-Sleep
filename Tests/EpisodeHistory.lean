import BanditRLProof.RL.EpisodeHistory

namespace Tests.EpisodeHistoryCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem start_chosen_test {Ω : Type*}
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
     (f : Ω → Fin 2 × Fin 1 → ℝ) (hf : knownBefore 2 0 x a π f) :
    knownBefore 2 0 x a π (fun ω s => f ω (s,π ω 0 0 s)) := by
  exact known_policy_test 2 0 0 x a π (by decide) f hf

theorem mid_chosen_test {Ω : Type*}
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
     (f : Ω → Fin 3 × Fin 2 → ℝ) (hf : knownBefore 4 5 x a π f) :
    knownBefore 4 5 x a π (fun ω s => f ω (s,π ω 5 2 s)) := by
  exact known_policy_test 4 5 2 x a π (by decide) f hf

theorem start_next_test {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π)
    (v : Ω → Fin 2 → ℝ) (hv : knownBefore 2 0 x a π v) :
    (∫ ω, v ω (x ω 0 (0+1)) ∂μ) =
      ∫ ω, ∫ z, v ω z ∂M.P 0 (x ω 0 0,a ω 0 0) ∂μ := by
  exact transition_average μ M s₀ 2 3 x a π hr 0 0 (by decide) (by decide) v hv

theorem mid_next_test {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π)
    (v : Ω → Fin 3 → ℝ) (hv : knownBefore 4 5 x a π v) :
    (∫ ω, v ω (x ω 5 (2+1)) ∂μ) =
      ∫ ω, ∫ z, v ω z ∂M.P 2 (x ω 5 2,a ω 5 2) ∂μ := by
  exact transition_average μ M s₀ 4 7 x a π hr 5 2 (by decide) (by decide) v hv

theorem start_state_test {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π)
    (v : Ω → Fin 2 → ℝ) (hv : knownBefore 2 0 x a π v) :
    (∫ ω, v ω (x ω 0 0) ∂μ) =
      ∫ ω, ∫ z, v ω z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) (π ω 0) 0 ∂μ := by
  exact state_occupancy μ M s₀ 2 3 x a π hr 0 0 (by decide) (by decide) v hv

theorem mid_state_test {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π)
    (v : Ω → Fin 3 → ℝ) (hv : knownBefore 4 5 x a π v) :
    (∫ ω, v ω (x ω 5 2) ∂μ) =
      ∫ ω, ∫ z, v ω z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) (π ω 5) 2 ∂μ := by
  exact state_occupancy μ M s₀ 4 7 x a π hr 5 2 (by decide) (by decide) v hv

end Tests.EpisodeHistoryCanary
