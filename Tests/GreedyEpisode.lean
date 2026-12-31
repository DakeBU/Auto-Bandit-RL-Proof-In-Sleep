import BanditRLProof.RL.GreedyEpisode
import Tests.ExplorationPrice

namespace Tests.GreedyEpisodeCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ExplorationPriceCanary

theorem empty_maximizer (M : Model (Fin 2) (Fin 2))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2)
    (q : ℕ → Fin 2 × Fin 2 → Fin 2 → ℝ)
    (hq : ∀ i < 2, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 2, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 2 2 2 2 (1/2)
    let N := fun i p => stageVisits x a (2-(i+1)) 0 p
    let P := fun i p => stageModel x a (2-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 2 (2-(i+1)) L (N i p)
    greedyEpisode 2 2 (1/2) M x a 0 (calendarAction M 2 b P) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    selected_episode 2 2 (1/2) M x a 0 q hq ht

theorem repeat_maximizer (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 3, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 3, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 3 2 3 5 (1/4)
    let N := fun i p => stageVisits x a (3-(i+1)) 4 p
    let P := fun i p => stageModel x a (3-(i+1)) 4 p (q i p)
    let b := fun i p => tabularBonus 3 (3-(i+1)) L (N i p)
    greedyEpisode 3 5 (1/4) M x a 4 (calendarAction M 3 b P) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    selected_episode 3 5 (1/4) M x a 4 q hq ht

theorem empty_pair_mean (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (π : ℕ → Fin 2 → Fin 2) (c : Fin 2 × Fin 2 → ℝ) (C : ℝ)
    (N : Fin 2 × Fin 2 → ℕ) (hc : ∀ p, c p ≤ C * (1 / Real.sqrt ((N p:ℝ)+1))) :
    (∫ p, c p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π 1) ≤
      C * (∫ p, 1 / Real.sqrt ((N p:ℝ)+1) ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π 1) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    charge_average_le M s₀ π 1 c C N hc

theorem repeat_pair_mean (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (π : ℕ → Fin 3 → Fin 2) (c : Fin 3 × Fin 2 → ℝ) (C : ℝ)
    (N : Fin 3 × Fin 2 → ℕ) (hc : ∀ p, c p ≤ C * (1 / Real.sqrt ((N p:ℝ)+1))) :
    (∫ p, c p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π 0) ≤
      C * (∫ p, 1 / Real.sqrt ((N p:ℝ)+1) ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π 0) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    charge_average_le M s₀ π 0 c C N hc

theorem empty_episode_total (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2) (π : ℕ → Fin 2 → Fin 2)
    (c : ℕ → Fin 2 × Fin 2 → ℝ) (C : ℝ)
    (hc : ∀ h < 2, ∀ p, c h p ≤ C * (1 / Real.sqrt ((stageVisits x a h 0 p:ℝ)+1))) :
    (∑ h ∈ range 2, ∫ p, c h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h)
      ≤ C * episodePrice 2 M s₀ x a 0 π := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    episode_charge_le 2 M s₀ x a 0 π c C hc

theorem repeat_episode_total (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (π : ℕ → Fin 3 → Fin 2)
    (c : ℕ → Fin 3 × Fin 2 → ℝ) (C : ℝ)
    (hc : ∀ h < 3, ∀ p, c h p ≤ C * (1 / Real.sqrt ((stageVisits x a h 4 p:ℝ)+1))) :
    (∑ h ∈ range 3, ∫ p, c h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h)
      ≤ C * episodePrice 3 M s₀ x a 4 π := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    episode_charge_le 3 M s₀ x a 4 π c C hc

theorem empty_episode_bound (M : Model (Fin 2) (Fin 2)) (s₀ : Fin 2)
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2) (π : ℕ → Fin 2 → Fin 2)
    (ha : modelAccuracy 2 2 (1/2) M x a)
    (hg : greedyEpisode 2 2 (1/2) M x a 0 π) :
    envelope (atStage M 2 0) s₀ - RL.BellmanRank.returnAt M 2 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      visitCoefficient 2 2 (tabularLog 2 2 2 2 (1/2)) * episodePrice 2 M s₀ x a 0 π := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    greedy_episode_regret 2 2 (1/2) M s₀ x a 0 π ha (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hg

theorem repeat_episode_bound (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3)
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (π : ℕ → Fin 3 → Fin 2)
    (ha : modelAccuracy 3 5 (1/4) M x a)
    (hg : greedyEpisode 3 5 (1/4) M x a 4 π) :
    envelope (atStage M 3 0) s₀ - RL.BellmanRank.returnAt M 3 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      visitCoefficient 3 3 (tabularLog 3 2 3 5 (1/4)) * episodePrice 3 M s₀ x a 4 π := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    greedy_episode_regret 3 5 (1/4) M s₀ x a 4 π ha (by decide) (by decide) (by decide) (by norm_num) (by norm_num) hg

end Tests.GreedyEpisodeCanary
