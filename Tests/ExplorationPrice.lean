import BanditRLProof.RL.ExplorationPrice

namespace Tests.ExplorationPriceCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

theorem empty_bonus_price :
    tabularBonus 2 1 1 0 ≤ 2 * 2 * Real.sqrt (2 * 1 / ((0:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    bonus_state_bound 2 2 1 0 1 (by decide) (by norm_num)

theorem repeat_bonus_price :
    tabularBonus 3 0 5 4 ≤ 2 * 3 * Real.sqrt (3 * 5 / ((4:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    bonus_state_bound 3 3 0 4 5 (by decide) (by norm_num)

theorem empty_bonus_signed (e : ℝ)
    (he : |e| ≤ 2 * Real.sqrt 2 * 2 * Real.sqrt (2 * 1 / ((0:ℝ)+1))) :
    tabularBonus 2 1 1 0 + e ≤ visitCoefficient 2 2 1 * (1 / Real.sqrt ((0:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    bonus_with_error 2 2 1 0 1 e (by decide) (by norm_num) (by simpa only [Nat.cast_ofNat,Nat.cast_zero] using he)

theorem repeat_bonus_signed (e : ℝ)
    (he : |e| ≤ 2 * Real.sqrt 2 * 3 * Real.sqrt (3 * 5 / ((4:ℝ)+1))) :
    tabularBonus 3 0 5 4 + e ≤ visitCoefficient 3 3 5 * (1 / Real.sqrt ((4:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    bonus_with_error 3 3 0 4 5 e (by decide) (by norm_num) he

theorem empty_charge_row (M : Model (Fin 2) (Fin 2))
    (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 2) (ha : modelAccuracy 2 2 (1/2) M x a)
    (q : ℕ → Fin 2 × Fin 2 → Fin 2 → ℝ)
    (hq : ∀ i < 2, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 2, ∀ p, ∑ z, q i p z = 1)
    (p : Fin 2 × Fin 2) :
    let L := tabularLog 2 2 2 2 (1/2)
    let N := fun i p => stageVisits x a (2-(i+1)) 0 p
    let P := fun i p => stageModel x a (2-(i+1)) 0 p (q i p)
    let b := fun i p => tabularBonus 2 (2-(i+1)) L (N i p)
    modelCharge M 2 b P 1 p ≤ visitCoefficient 2 2 L *
      (1 / Real.sqrt ((stageVisits x a 1 0 p:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    planned_charge_bound 2 2 (1/2) M x a ha 0 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) q hq ht 1 (by decide) p

theorem repeat_charge_row (M : Model (Fin 3) (Fin 2))
    (x : ℕ → ℕ → Fin 3) (a : ℕ → ℕ → Fin 2) (ha : modelAccuracy 3 5 (1/4) M x a)
    (q : ℕ → Fin 3 × Fin 2 → Fin 3 → ℝ)
    (hq : ∀ i < 3, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < 3, ∀ p, ∑ z, q i p z = 1)
    (p : Fin 3 × Fin 2) :
    let L := tabularLog 3 2 3 5 (1/4)
    let N := fun i p => stageVisits x a (3-(i+1)) 4 p
    let P := fun i p => stageModel x a (3-(i+1)) 4 p (q i p)
    let b := fun i p => tabularBonus 3 (3-(i+1)) L (N i p)
    modelCharge M 3 b P 0 p ≤ visitCoefficient 3 3 L *
      (1 / Real.sqrt ((stageVisits x a 0 4 p:ℝ)+1)) := by
  simpa only [Nat.cast_ofNat, Nat.cast_one, Nat.cast_zero] using
    planned_charge_bound 3 5 (1/4) M x a ha 4 (by decide) (by decide) (by decide) (by decide) (by norm_num) (by norm_num) q hq ht 0 (by decide) p

end Tests.ExplorationPriceCanary
