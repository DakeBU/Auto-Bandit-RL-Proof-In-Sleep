import BanditRLProof.RL.RefinedEpisode
import Tests.ExcessWeight
import Tests.GapTransfer
import Tests.EpisodeCharges

namespace Tests.RefinedEpisodeCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ExcessWeightCanary
open Tests.GapTransferCanary
open Tests.EpisodeChargesCanary

theorem witness_initial (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (hc : ∀ j < 1, ∀ p, 0 ≤ c j p) (hg : greedyEpisode 1 1 δ M x a 0 π)
    (hf : ∀ j < 1, ∀ p, ∀ w : Fin 1 → ℝ, (∀ y, 0 ≤ w y) → ∑ y, w y = 1 →
      ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
        |(∑ y, stageModel x a j 0 p w y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) :
    envelope (atStage M 1 0) s₀ - RL.BellmanRank.returnAt M 1 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range 1, ∫ p, refinedCost 1 1 0 δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  greedy_episode_cost M x a 1 1 0 δ (by decide) (by decide) hd hu he s₀ π c hc hg hf

theorem witness_interior (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 4 6 3 δ M x a)
    (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (hc : ∀ j < 4, ∀ p, 0 ≤ c j p) (hg : greedyEpisode 4 6 δ M x a 3 π)
    (hf : ∀ j < 4, ∀ p, ∀ w : Fin 3 → ℝ, (∀ y, 0 ≤ w y) → ∑ y, w y = 1 →
      ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((4 : ℕ):ℝ)) →
        |(∑ y, stageModel x a j 3 p w y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(4 : ℕ) + c j p) :
    envelope (atStage M 4 0) s₀ - RL.BellmanRank.returnAt M 4 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range 4, ∫ p, refinedCost 4 6 3 δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  greedy_episode_cost M x a 4 6 3 δ (by decide) (by decide) hd hu he s₀ π c hc hg hf

theorem remainder_initial (δ C : ℝ)
    (hd : 0 < δ) (hu : δ < 1)
    (hC : 0 ≤ C) :
    0 ≤ tabularPenalty 1 1 C (Real.log (2 * ((1 : ℕ):ℝ)^2 * (1 : ℕ) * (1 : ℕ) * (1 : ℕ) / δ)) 0 :=
  penalty_nonnegative 1 1 1 1 δ C (by decide) (by decide) (by decide) (by decide) hd hu hC 0

theorem remainder_interior (δ C : ℝ)
    (hd : 0 < δ) (hu : δ < 1)
    (hC : 0 ≤ C) :
    0 ≤ tabularPenalty 3 4 C (Real.log (2 * ((3 : ℕ):ℝ)^2 * 2 * (4 : ℕ) * (6 : ℕ) / δ)) 17 :=
  penalty_nonnegative 3 2 4 6 δ C (by decide) (by decide) (by decide) (by decide) hd hu hC 17

theorem episode_initial (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (ha : modelAccuracy 1 1 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1) (C : ℝ) (hC : 0 ≤ C) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    let c := fun j p => tabularPenalty 1 1 C
      (Real.log (2 * ((1 : ℕ):ℝ)^2 * (1 : ℕ) * (1 : ℕ) * (1 : ℕ) / δ)) (stageVisits x a j 0 p)
    (∀ j < 1, ∀ s u, tabularQ (reverseData M 1).r b P (1-j) (s,u) ≤
      tabularQ (reverseData M 1).r b P (1-j) (s,π j s)) →
    (∀ j < 1, ∀ p, ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 0 p (q (1-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) →
    envelope (atStage M 1 0) s₀ - RL.BellmanRank.returnAt M 1 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range 1, ∫ p, refinedCost 1 1 0 δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  lemma_6_11 M x a 1 1 0 δ (by decide) (by decide) hd hu ha q hq ht s₀ π C hC

theorem episode_interior (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (ha : modelAccuracy 4 6 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 4, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 4, ∀ p, ∑ z, q i p z = 1)
    (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2) (C : ℝ) (hC : 0 ≤ C) :
    let L := tabularLog 3 2 4 6 δ
    let N := fun i p => stageVisits x a (4-(i+1)) 3 p
    let P := fun i p => stageModel x a (4-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 4 (4-(i+1)) L (N i p)
    let c := fun j p => tabularPenalty 3 4 C
      (Real.log (2 * ((3 : ℕ):ℝ)^2 * 2 * (4 : ℕ) * (6 : ℕ) / δ)) (stageVisits x a j 3 p)
    (∀ j < 4, ∀ s u, tabularQ (reverseData M 4).r b P (4-j) (s,u) ≤
      tabularQ (reverseData M 4).r b P (4-j) (s,π j s)) →
    (∀ j < 4, ∀ p, ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((4 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 3 p (q (4-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(4 : ℕ) + c j p) →
    envelope (atStage M 4 0) s₀ - RL.BellmanRank.returnAt M 4 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range 4, ∫ p, refinedCost 4 6 3 δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  lemma_6_11 M x a 4 6 3 δ (by decide) (by decide) hd hu ha q hq ht s₀ π C hC

end Tests.RefinedEpisodeCanary
