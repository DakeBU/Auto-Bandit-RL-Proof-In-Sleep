import BanditRLProof.RL.EpisodeRegret
import Tests.EpisodeHistory
import Tests.EpisodeOccupancy
import Tests.EpisodeReturn

namespace Tests.EpisodeRegretCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.EpisodeHistoryCanary
open Tests.EpisodeOccupancyCanary
open Tests.EpisodeReturnCanary

theorem start_gap_range (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
     (π : ℕ → Fin 2 → Fin 1) :
    envelope (atStage M 2 0) s₀ -
      RL.BellmanRank.returnAt M 2 π (fun _ => measurable_of_finite _) 0 s₀ ∈ Set.Icc 0 (2:ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    episode_gap_range M s₀ 2 π

theorem mid_gap_range (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
     (π : ℕ → Fin 3 → Fin 2) :
    envelope (atStage M 4 0) s₀ -
      RL.BellmanRank.returnAt M 4 π (fun _ => measurable_of_finite _) 0 s₀ ∈ Set.Icc 0 (4:ℝ) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    episode_gap_range M s₀ 4 π

theorem start_reward_form {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π) :
    expectedRegret μ M s₀ 2 3 π =
      ∫ ω, 3 * envelope (atStage M 2 0) s₀ -
        (∑ k ∈ range 3, ∑ h ∈ range 2, M.r h (x ω k h,a ω k h)) ∂μ := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    regret_reward_identity μ M s₀ 2 3 x a π hr

theorem mid_reward_form {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π) :
    expectedRegret μ M s₀ 4 7 π =
      ∫ ω, 7 * envelope (atStage M 4 0) s₀ -
        (∑ k ∈ range 7, ∑ h ∈ range 4, M.r h (x ω k h,a ω k h)) ∂μ := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    regret_reward_identity μ M s₀ 4 7 x a π hr

theorem start_trivial_bound {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (π : Ω → ℕ → ℕ → Fin 2 → Fin 1) :
    expectedRegret μ M s₀ 2 3 π ∈ Set.Icc 0 ((3:ℝ)*2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    expected_regret_range μ M s₀ 2 3 π

theorem mid_trivial_bound {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (π : Ω → ℕ → ℕ → Fin 3 → Fin 2) :
    expectedRegret μ M s₀ 4 7 π ∈ Set.Icc 0 ((7:ℝ)*4) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    expected_regret_range μ M s₀ 4 7 π

theorem start_event_comparison {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π)
    (C δ : ℝ) (hc : 0 ≤ C) (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hcst : ∀ ω ∈ E, ∀ k < 3,
      envelope (atStage M 2 0) s₀ - RL.BellmanRank.returnAt M 2 (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ≤
        C * (∑ h ∈ range 2, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h)) :
    expectedRegret μ M s₀ 2 3 π ≤ C * (2 * 2 * Real.sqrt ((2:ℝ)*1*3)) + δ * ((3:ℝ)*2) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    regret_by_visit_cost μ M s₀ 2 3 x a π hr C δ hc E he hb hcst

theorem mid_event_comparison {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π)
    (C δ : ℝ) (hc : 0 ≤ C) (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hcst : ∀ ω ∈ E, ∀ k < 7,
      envelope (atStage M 4 0) s₀ - RL.BellmanRank.returnAt M 4 (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ≤
        C * (∑ h ∈ range 4, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h)) :
    expectedRegret μ M s₀ 4 7 π ≤ C * (2 * 4 * Real.sqrt ((3:ℝ)*2*7)) + δ * ((7:ℝ)*4) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one] using
    regret_by_visit_cost μ M s₀ 4 7 x a π hr C δ hc E he hb hcst

end Tests.EpisodeRegretCanary
