import BanditRLProof.RL.OptimismGap
import Tests.WeightedEpisode
import Tests.RestartedRollout

namespace Tests.OptimismGapCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.WeightedEpisodeCanary
open Tests.RestartedRolloutCanary

theorem target_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    ∀ j ≤ 1, ∀ s, envelope (atStage M 1 j) s ≤ calendarValue M 1 b P j s :=
  target_optimism M x a 1 1 0 δ (by decide) (by decide) hd hu he q hq ht

theorem target_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 5 7 3 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 5, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 5, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 3 2 5 7 δ
    let N := fun i p => stageVisits x a (5-(i+1)) 3 p
    let P := fun i p => stageModel x a (5-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 5 (5-(i+1)) L (N i p)
    ∀ j ≤ 5, ∀ s, envelope (atStage M 5 j) s ≤ calendarValue M 5 b P j s :=
  target_optimism M x a 5 7 3 δ (by decide) (by decide) hd hu he q hq ht

theorem bonus_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (p : Fin 1 × Fin 1)
    (w : Fin 1 → ℝ) (hw : ∀ y, 0 ≤ w y) (ht : ∑ y, w y = 1) :
    |(∑ y, stageModel x a 0 0 p w y * trueContinuation M 1 0 y) -
      ∫ y, trueContinuation M 1 0 y ∂M.P 0 p| ≤
    tabularBonus 1 0 (tabularLog 1 1 1 1 δ) (stageVisits x a 0 0 p) :=
  true_value_bonus M x a 1 1 0 δ (by decide) (by decide) hd hu he 0 (by decide) p w hw ht

theorem bonus_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 5 7 3 δ M x a)
    (p : Fin 3 × Fin 2)
    (w : Fin 3 → ℝ) (hw : ∀ y, 0 ≤ w y) (ht : ∑ y, w y = 1) :
    |(∑ y, stageModel x a 4 3 p w y * trueContinuation M 5 4 y) -
      ∫ y, trueContinuation M 5 4 y ∂M.P 4 p| ≤
    tabularBonus 5 4 (tabularLog 3 2 5 7 δ) (stageVisits x a 4 3 p) :=
  true_value_bonus M x a 5 7 3 δ (by decide) (by decide) hd hu he 4 (by decide) p w hw ht

theorem box_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    ∀ j ≤ 1, ∀ s, optimismGap M 1 b P j s ∈ Set.Icc 0 ((1 : ℕ):ℝ) :=
  gap_box M x a 1 1 0 δ (by decide) (by decide) hd hu he q hq ht

theorem box_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 5 7 3 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 5, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 5, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog 3 2 5 7 δ
    let N := fun i p => stageVisits x a (5-(i+1)) 3 p
    let P := fun i p => stageModel x a (5-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 5 (5-(i+1)) L (N i p)
    ∀ j ≤ 5, ∀ s, optimismGap M 5 b P j s ∈ Set.Icc 0 ((5 : ℕ):ℝ) :=
  gap_box M x a 5 7 3 δ (by decide) (by decide) hd hu he q hq ht

theorem charge_bound_unit (M : Model (Fin 1) (Fin 1))
    (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 1 1 0 δ M x a)
    (q : ℕ → Fin 1 × Fin 1 → Fin 1 → ℝ)
    (hq : ∀ i < 1, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 1, ∀ p, ∑ z, q i p z = 1)
    (c : ℕ → Fin 1 × Fin 1 → ℝ) :
    let L := tabularLog 1 1 1 1 δ
    let N := fun i p => stageVisits x a (1-(i+1)) 0 p
    let P := fun i p => stageModel x a (1-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 1 (1-(i+1)) L (N i p)
    let Δ := optimismGap M 1 b P
    let α := fun j p => 2 * tabularBonus 1 j L (stageVisits x a j 0 p) + c j p
    (∀ j < 1, ∀ p, ∀ f : Fin 1 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((1 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 0 p (q (1-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/(1 : ℕ) + c j p) →
    ∀ j < 1, ∀ p, modelCharge M 1 b P j p ≤ α j p + (∫ y, Δ (j+1) y ∂M.P j p)/(1 : ℕ) :=
  refined_charge M x a 1 1 0 δ (by decide) (by decide) hd hu he q hq ht c

theorem charge_bound_later (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (δ : ℝ)
    (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy 5 7 3 δ M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 5, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 5, ∀ p, ∑ z, q i p z = 1)
    (c : ℕ → Fin 3 × Fin 2 → ℝ) :
    let L := tabularLog 3 2 5 7 δ
    let N := fun i p => stageVisits x a (5-(i+1)) 3 p
    let P := fun i p => stageModel x a (5-(i+1)) 3 p (q i p)
    let b := fun i p => tabularBonus 5 (5-(i+1)) L (N i p)
    let Δ := optimismGap M 5 b P
    let α := fun j p => 2 * tabularBonus 5 j L (stageVisits x a j 3 p) + c j p
    (∀ j < 5, ∀ p, ∀ f : Fin 3 → ℝ, (∀ y, f y ∈ Set.Icc 0 ((5 : ℕ):ℝ)) →
      |(∑ y, stageModel x a j 3 p (q (5-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/5 + c j p) →
    ∀ j < 5, ∀ p, modelCharge M 5 b P j p ≤ α j p + (∫ y, Δ (j+1) y ∂M.P j p)/5 :=
  refined_charge M x a 5 7 3 δ (by decide) (by decide) hd hu he q hq ht c

end Tests.OptimismGapCanary
