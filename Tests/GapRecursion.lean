import BanditRLProof.RL.GapRecursion
import Tests.WeightedEpisode
import Tests.RestartedRollout
import Tests.OptimismGap

namespace Tests.GapRecursionCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.WeightedEpisodeCanary
open Tests.RestartedRolloutCanary
open Tests.OptimismGapCanary

theorem action_bound_unit (M : Model (Fin 1) (Fin 1)) (b : ℕ → Fin 1 × Fin 1 → ℝ)
    (P : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (s : Fin 1) (u : Fin 1)
    (hg : ∀ a, tabularQ (reverseData M 1).r b P (1-0) (s,a) ≤
      tabularQ (reverseData M 1).r b P (1-0) (s,u)) :
    optimismGap M 1 b P 0 s ≤ modelCharge M 1 b P 0 (s,u) +
      ∫ y, optimismGap M 1 b P (0+1) y ∂M.P 0 (s,u) :=
  gap_step M 1 b P 0 (by decide) s u hg

theorem action_bound_later (M : Model (Fin 3) (Fin 2)) (b : ℕ → Fin 3 × Fin 2 → ℝ)
    (P : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (s : Fin 3) (u : Fin 2)
    (hg : ∀ a, tabularQ (reverseData M 5).r b P (5-4) (s,a) ≤
      tabularQ (reverseData M 5).r b P (5-4) (s,u)) :
    optimismGap M 5 b P 4 s ≤ modelCharge M 5 b P 4 (s,u) +
      ∫ y, optimismGap M 5 b P (4+1) y ∂M.P 4 (s,u) :=
  gap_step M 5 b P 4 (by decide) s u hg

theorem recursive_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin 1 → Fin 1) (c : ℕ → Fin 1 × Fin 1 → ℝ) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    let Δ := optimismGap M 1 b P
    let α := fun j p => 2 * tabularBonus 1 j L (stageVisits x a j 0 p) + c j p
    (∀ j < 1, ∀ s u, tabularQ (reverseData M 1).r b P (1-j) (s,u) ≤
      tabularQ (reverseData M 1).r b P (1-j) (s,π j s)) →
    (∀ j < 1, ∀ p, ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 0 p (q (1-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) →
    ∀ j < 1, ∀ s, Δ j s ≤ α j (s,π j s) +
      (1 + ((1 : ℕ):ℝ)⁻¹) * ∫ y, Δ (j+1) y ∂M.P j (s,π j s) :=
  gap_iteration M x a 1 1 0 δ (by decide) (by decide) hd hu he q hq ht π c

theorem recursive_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 5 7 3 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 5, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 5, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin 3 → Fin 2) (c : ℕ → Fin 3 × Fin 2 → ℝ) :
    let L := tabularLog 3 2 5 7 δ
    let N := fun i p => stageVisits x a (5-(i+1)) 3 p
    let P := fun i p => stageModel x a (5-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 5 (5-(i+1)) L (N i p)
    let Δ := optimismGap M 5 b P
    let α := fun j p => 2 * tabularBonus 5 j L (stageVisits x a j 3 p) + c j p
    (∀ j < 5, ∀ s u, tabularQ (reverseData M 5).r b P (5-j) (s,u) ≤
      tabularQ (reverseData M 5).r b P (5-j) (s,π j s)) →
    (∀ j < 5, ∀ p, ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((5 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 3 p (q (5-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/5 + c j p) →
    ∀ j < 5, ∀ s, Δ j s ≤ α j (s,π j s) +
      (1 + ((5 : ℕ):ℝ)⁻¹) * ∫ y, Δ (j+1) y ∂M.P j (s,π j s) :=
  gap_iteration M x a 5 7 3 δ (by decide) (by decide) hd hu he q hq ht π c

theorem restart_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin 1 → Fin 1) (c : ℕ → Fin 1 × Fin 1 → ℝ) (hc : ∀ j < 1, ∀ p, 0 ≤ c j p) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    let Δ := optimismGap M 1 b P
    let α := fun j p => 2 * tabularBonus 1 j L (stageVisits x a j 0 p) + c j p
    (∀ j < 1, ∀ s u, tabularQ (reverseData M 1).r b P (1-j) (s,u) ≤
      tabularQ (reverseData M 1).r b P (1-j) (s,π j s)) →
    (∀ j < 1, ∀ p, ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 0 p (q (1-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) →
    ∀ j ≤ 1, ∀ s,
      let cost := fun i => ∫ p, α (j+i) p ∂RL.BellmanRank.pairLaw
        (restartModel M j) (Measure.dirac s) (fun l => π (j+l)) i
      Δ j s ≤ ∑ i ∈ range (1-j), (1 + ((1 : ℕ):ℝ)⁻¹)^i * cost i ∧
      (∑ i ∈ range (1-j), (1 + ((1 : ℕ):ℝ)⁻¹)^i * cost i) ≤ Real.exp 1 * ∑ i ∈ range (1-j), cost i :=
  gap_estimate M x a 1 1 0 δ (by decide) (by decide) hd hu he q hq ht π c hc

theorem restart_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 5 7 3 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 5, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 5, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin 3 → Fin 2) (c : ℕ → Fin 3 × Fin 2 → ℝ) (hc : ∀ j < 5, ∀ p, 0 ≤ c j p) :
    let L := tabularLog 3 2 5 7 δ
    let N := fun i p => stageVisits x a (5-(i+1)) 3 p
    let P := fun i p => stageModel x a (5-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 5 (5-(i+1)) L (N i p)
    let Δ := optimismGap M 5 b P
    let α := fun j p => 2 * tabularBonus 5 j L (stageVisits x a j 3 p) + c j p
    (∀ j < 5, ∀ s u, tabularQ (reverseData M 5).r b P (5-j) (s,u) ≤
      tabularQ (reverseData M 5).r b P (5-j) (s,π j s)) →
    (∀ j < 5, ∀ p, ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((5 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 3 p (q (5-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/5 + c j p) →
    ∀ j ≤ 5, ∀ s,
      let cost := fun i => ∫ p, α (j+i) p ∂RL.BellmanRank.pairLaw
        (restartModel M j) (Measure.dirac s) (fun l => π (j+l)) i
      Δ j s ≤ ∑ i ∈ range (5-j), (1 + ((5 : ℕ):ℝ)⁻¹)^i * cost i ∧
      (∑ i ∈ range (5-j), (1 + ((5 : ℕ):ℝ)⁻¹)^i * cost i) ≤ Real.exp 1 * ∑ i ∈ range (5-j), cost i :=
  gap_estimate M x a 5 7 3 δ (by decide) (by decide) hd hu he q hq ht π c hc

theorem combined_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (ha : modelAccuracy 1 1 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin 1 → Fin 1) (C : ℝ) (hC : 0 ≤ C) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    let Δ := optimismGap M 1 b P
    let c := fun j p => tabularPenalty 1 1 C
      (Real.log (2 * ((1 : ℕ):ℝ)^2 * (1:ℕ) * (1:ℕ) * (1:ℕ) / δ)) (stageVisits x a j 0 p)
    let α := fun j p => 2 * tabularBonus 1 j L (stageVisits x a j 0 p) + c j p
    (∀ j < 1, ∀ s u, tabularQ (reverseData M 1).r b P (1-j) (s,u) ≤
      tabularQ (reverseData M 1).r b P (1-j) (s,π j s)) →
    (∀ j < 1, ∀ p, ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 0 p (q (1-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) →
    (∀ j < 1, ∀ s, Δ j s ≤ α j (s,π j s) +
      (1 + ((1 : ℕ):ℝ)⁻¹) * ∫ y, Δ (j+1) y ∂M.P j (s,π j s)) ∧
    ∀ j ≤ 1, ∀ s,
      let cost := fun i => ∫ p, α (j+i) p ∂RL.BellmanRank.pairLaw
        (restartModel M j) (Measure.dirac s) (fun l => π (j+l)) i
      Δ j s ≤ ∑ i ∈ range (1-j), (1 + ((1 : ℕ):ℝ)⁻¹)^i * cost i ∧
      (∑ i ∈ range (1-j), (1 + ((1 : ℕ):ℝ)⁻¹)^i * cost i) ≤ Real.exp 1 * ∑ i ∈ range (1-j), cost i :=
  lemma_6_10 M x a 1 1 0 δ (by decide) (by decide) hd hu ha q hq ht π C hC

theorem combined_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (ha : modelAccuracy 5 7 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 5, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 5, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin 3 → Fin 2) (C : ℝ) (hC : 0 ≤ C) :
    let L := tabularLog 3 2 5 7 δ
    let N := fun i p => stageVisits x a (5-(i+1)) 3 p
    let P := fun i p => stageModel x a (5-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 5 (5-(i+1)) L (N i p)
    let Δ := optimismGap M 5 b P
    let c := fun j p => tabularPenalty 3 5 C
      (Real.log (2 * ((3 : ℕ):ℝ)^2 * 2 * 5 * 7 / δ)) (stageVisits x a j 3 p)
    let α := fun j p => 2 * tabularBonus 5 j L (stageVisits x a j 3 p) + c j p
    (∀ j < 5, ∀ s u, tabularQ (reverseData M 5).r b P (5-j) (s,u) ≤
      tabularQ (reverseData M 5).r b P (5-j) (s,π j s)) →
    (∀ j < 5, ∀ p, ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((5 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 3 p (q (5-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/5 + c j p) →
    (∀ j < 5, ∀ s, Δ j s ≤ α j (s,π j s) +
      (1 + ((5 : ℕ):ℝ)⁻¹) * ∫ y, Δ (j+1) y ∂M.P j (s,π j s)) ∧
    ∀ j ≤ 5, ∀ s,
      let cost := fun i => ∫ p, α (j+i) p ∂RL.BellmanRank.pairLaw
        (restartModel M j) (Measure.dirac s) (fun l => π (j+l)) i
      Δ j s ≤ ∑ i ∈ range (5-j), (1 + ((5 : ℕ):ℝ)⁻¹)^i * cost i ∧
      (∑ i ∈ range (5-j), (1 + ((5 : ℕ):ℝ)⁻¹)^i * cost i) ≤ Real.exp 1 * ∑ i ∈ range (5-j), cost i :=
  lemma_6_10 M x a 5 7 3 δ (by decide) (by decide) hd hu ha q hq ht π C hC

end Tests.GapRecursionCanary
