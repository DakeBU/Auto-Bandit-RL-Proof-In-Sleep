import BanditRLProof.RL.EpisodeReturn
import Tests.EpisodeHistory
import Tests.EpisodeOccupancy

namespace Tests.EpisodeReturnCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.EpisodeHistoryCanary
open Tests.EpisodeOccupancyCanary

theorem start_reward_sum (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
     (π : ℕ → Fin 2 → Fin 1) :
    RL.BellmanRank.returnAt M 2 π (fun _ => measurable_of_finite _) 0 s₀ =
      ∑ h ∈ range 2, ∫ p, M.r h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  exact reward_by_occupancy M s₀ 2 π

theorem mid_reward_sum (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
     (π : ℕ → Fin 3 → Fin 2) :
    RL.BellmanRank.returnAt M 4 π (fun _ => measurable_of_finite _) 0 s₀ =
      ∑ h ∈ range 4, ∫ p, M.r h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  exact reward_by_occupancy M s₀ 4 π

theorem start_prior_weight {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π)
    (w : Ω → ℝ) (hw : knownBefore 2 0 x a π w) :
    (∫ ω, w ω * M.r 0 (x ω 0 0,a ω 0 0) ∂μ) =
      ∫ ω, w ω * (∫ p, M.r 0 p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 0) 0) ∂μ := by
  exact weighted_reward μ M s₀ 2 3 x a π hr 0 0 (by decide) (by decide) w hw

theorem mid_prior_weight {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π)
    (w : Ω → ℝ) (hw : knownBefore 4 5 x a π w) :
    (∫ ω, w ω * M.r 2 (x ω 5 2,a ω 5 2) ∂μ) =
      ∫ ω, w ω * (∫ p, M.r 2 p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω 5) 2) ∂μ := by
  exact weighted_reward μ M s₀ 4 7 x a π hr 5 2 (by decide) (by decide) w hw

theorem start_conditional_mean {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 2) (Fin 1)) (s₀ : Fin 2)
    (x : Ω → ℕ → ℕ → Fin 2) (a : Ω → ℕ → ℕ → Fin 1) (π : Ω → ℕ → ℕ → Fin 2 → Fin 1)
    (hr : followsModel μ M s₀ 2 3 x a π)
      (w : Ω → ℝ) (hw : knownBefore 2 0 x a π w) :
    (∫ ω, w ω * RL.BellmanRank.returnAt M 2 (π ω 0) (fun _ => measurable_of_finite _) 0 s₀ ∂μ) =
      ∫ ω, w ω * (∑ h ∈ range 2, M.r h (x ω 0 h,a ω 0 h)) ∂μ := by
  exact expected_episode_reward μ M s₀ 2 3 x a π hr 0 (by decide) w hw

theorem mid_conditional_mean {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : Ω → ℕ → ℕ → Fin 3) (a : Ω → ℕ → ℕ → Fin 2) (π : Ω → ℕ → ℕ → Fin 3 → Fin 2)
    (hr : followsModel μ M s₀ 4 7 x a π)
      (w : Ω → ℝ) (hw : knownBefore 4 5 x a π w) :
    (∫ ω, w ω * RL.BellmanRank.returnAt M 4 (π ω 5) (fun _ => measurable_of_finite _) 0 s₀ ∂μ) =
      ∫ ω, w ω * (∑ h ∈ range 4, M.r h (x ω 5 h,a ω 5 h)) ∂μ := by
  exact expected_episode_reward μ M s₀ 4 7 x a π hr 5 (by decide) w hw

end Tests.EpisodeReturnCanary
