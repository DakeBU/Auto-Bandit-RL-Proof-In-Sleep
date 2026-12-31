import BanditRLProof.RL.EpisodeCharges
import Tests.ExcessWeight
import Tests.GapTransfer

namespace Tests.EpisodeChargesCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ExcessWeightCanary
open Tests.GapTransferCanary

theorem charges_empty (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1)
    (v : ℕ → Fin 1 → ℝ) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (m : ℕ → Fin 1 × Fin 1 → ℝ) (hm : ∀ j < 0, ∀ p, m j p ≤ c j p + tailTransfer M v j p / (0 : ℕ)) :
    (∑ j ∈ range 0, ∫ p, m j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) ≤
      (∑ j ∈ range 0, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) +
      ((0 : ℕ):ℝ)⁻¹ * ∑ j ∈ range 0, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) :=
  charge_total M s₀ π 0 v c m hm

theorem charges_interior (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2)
    (v : ℕ → Fin 3 → ℝ) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (m : ℕ → Fin 3 × Fin 2 → ℝ) (hm : ∀ j < 4, ∀ p, m j p ≤ c j p + tailTransfer M v j p / (4 : ℕ)) :
    (∑ j ∈ range 4, ∫ p, m j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) ≤
      (∑ j ∈ range 4, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) +
      ((4 : ℕ):ℝ)⁻¹ * ∑ j ∈ range 4, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) :=
  charge_total M s₀ π 4 v c m hm

theorem budget_initial (M : Model (Fin 1) (Fin 1)) (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1)
    (v : ℕ → Fin 1 → ℝ) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (hc : ∀ j < 1, ∀ p, 0 ≤ c j p)
    (ht : ∀ s, v 1 s = 0)
    (hs : ∀ j < 1, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + ((1 : ℕ):ℝ)⁻¹) * tailTransfer M v j (s,π j s))
    (m : ℕ → Fin 1 × Fin 1 → ℝ) (hm : ∀ j < 1, ∀ p, m j p ≤ c j p + tailTransfer M v j p / (1 : ℕ)) :
    (∑ j ∈ range 1, ∫ p, m j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) ≤
      Real.exp 1 * ∑ j ∈ range 1, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  charge_budget M s₀ π 1 (by decide) v c hc ht hs m hm

theorem budget_interior (M : Model (Fin 3) (Fin 2)) (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2)
    (v : ℕ → Fin 3 → ℝ) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (hc : ∀ j < 4, ∀ p, 0 ≤ c j p)
    (ht : ∀ s, v 4 s = 0)
    (hs : ∀ j < 4, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + ((4 : ℕ):ℝ)⁻¹) * tailTransfer M v j (s,π j s))
    (m : ℕ → Fin 3 × Fin 2 → ℝ) (hm : ∀ j < 4, ∀ p, m j p ≤ c j p + tailTransfer M v j p / (4 : ℕ)) :
    (∑ j ∈ range 4, ∫ p, m j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) ≤
      Real.exp 1 * ∑ j ∈ range 4, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  charge_budget M s₀ π 4 (by decide) v c hc ht hs m hm

theorem loss_initial (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (ho : targetAccuracy 1 1 0 δ M x a) (hd : 0 < δ) (hu : δ < 1) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    (∀ j < 1, ∀ s u, tabularQ (reverseData M 1).r b P (1-j) (s,u) ≤
      tabularQ (reverseData M 1).r b P (1-j) (s,π j s)) →
    envelope (atStage M 1 0) s₀ - RL.BellmanRank.returnAt M 1 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      ∑ j ∈ range 1, ∫ p, modelCharge M 1 b P j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  optimal_charge M x a 1 1 0 δ s₀ π q hq ht ho (by decide) (by decide) hd hu

theorem loss_interior (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 4, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 4, ∀ p, ∑ z, q i p z = 1)
    (ho : targetAccuracy 4 6 3 δ M x a) (hd : 0 < δ) (hu : δ < 1) :
    let L := tabularLog 3 2 4 6 δ
    let N := fun i p => stageVisits x a (4-(i+1)) 3 p
    let P := fun i p => stageModel x a (4-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 4 (4-(i+1)) L (N i p)
    (∀ j < 4, ∀ s u, tabularQ (reverseData M 4).r b P (4-j) (s,u) ≤
      tabularQ (reverseData M 4).r b P (4-j) (s,π j s)) →
    envelope (atStage M 4 0) s₀ - RL.BellmanRank.returnAt M 4 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      ∑ j ∈ range 4, ∫ p, modelCharge M 4 b P j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  optimal_charge M x a 4 6 3 δ s₀ π q hq ht ho (by decide) (by decide) hd hu

theorem policy_initial (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (s₀ : Fin 1) (π : ℕ → Fin 1 → Fin 1) (c : ℕ → Fin 1 × Fin 1 → ℝ)
    (hc : ∀ j < 1, ∀ p, 0 ≤ c j p) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    (∀ j < 1, ∀ s u, tabularQ (reverseData M 1).r b P (1-j) (s,u) ≤
      tabularQ (reverseData M 1).r b P (1-j) (s,π j s)) →
    (∀ j < 1, ∀ p, ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 0 p (q (1-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) →
    envelope (atStage M 1 0) s₀ - RL.BellmanRank.returnAt M 1 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range 1, ∫ p, refinedCost 1 1 0 δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  refined_episode M x a 1 1 0 δ (by decide) (by decide) hd hu he q hq ht s₀ π c hc

theorem policy_interior (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 4 6 3 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 4, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 4, ∀ p, ∑ z, q i p z = 1)
    (s₀ : Fin 3) (π : ℕ → Fin 3 → Fin 2) (c : ℕ → Fin 3 × Fin 2 → ℝ)
    (hc : ∀ j < 4, ∀ p, 0 ≤ c j p) :
    let L := tabularLog 3 2 4 6 δ
    let N := fun i p => stageVisits x a (4-(i+1)) 3 p
    let P := fun i p => stageModel x a (4-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 4 (4-(i+1)) L (N i p)
    (∀ j < 4, ∀ s u, tabularQ (reverseData M 4).r b P (4-j) (s,u) ≤
      tabularQ (reverseData M 4).r b P (4-j) (s,π j s)) →
    (∀ j < 4, ∀ p, ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((4 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 3 p (q (4-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(4 : ℕ) + c j p) →
    envelope (atStage M 4 0) s₀ - RL.BellmanRank.returnAt M 4 π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range 4, ∫ p, refinedCost 4 6 3 δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j :=
  refined_episode M x a 4 6 3 δ (by decide) (by decide) hd hu he q hq ht s₀ π c hc

end Tests.EpisodeChargesCanary
