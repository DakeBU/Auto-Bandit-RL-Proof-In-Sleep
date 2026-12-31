import BanditRLProof.RL.TableHistory
import Tests.ProductSelection
import Tests.VisitAddress

namespace Tests.TableHistoryCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ProductSelectionCanary
open Tests.VisitAddressCanary

theorem first_transfer_query (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π) (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) (v : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1))
    (hp : pastAgrees 1 (0 : Fin 1).val (x ω) (a ω) (x v) (a v)) (t : ℕ) (ht : t ≤ 1)
    (hs : ∀ l : Fin 1, l.val < t →
      ω (rowAddress (x ω) (a ω) (0 : Fin 1) l) = v (rowAddress (x ω) (a ω) (0 : Fin 1) l)) :
    (∀ j ≤ t, x ω (0 : Fin 1).val j = x v (0 : Fin 1).val j) ∧ (∀ j < t, a ω (0 : Fin 1).val j = a v (0 : Fin 1).val j) := by
  exact prefix_agrees s₀ x a π hr 0 ω v hp t ht hs

theorem later_transfer_query (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π) (ω : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2)) (v : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2))
    (hp : pastAgrees 3 (3 : Fin 4).val (x ω) (a ω) (x v) (a v)) (t : ℕ) (ht : t ≤ 3)
    (hs : ∀ l : Fin 3, l.val < t →
      ω (rowAddress (x ω) (a ω) (3 : Fin 4) l) = v (rowAddress (x ω) (a ω) (3 : Fin 4) l)) :
    (∀ j ≤ t, x ω (3 : Fin 4).val j = x v (3 : Fin 4).val j) ∧ (∀ j < t, a ω (3 : Fin 4).val j = a v (3 : Fin 4).val j) := by
  exact prefix_agrees s₀ x a π hr 3 ω v hp t ht hs

theorem first_past_query (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) (z : Fin 1) :
    let v := Function.update ω (rowAddress (x ω) (a ω) (0 : Fin 1) (0 : Fin 1)) z
    pastAgrees 1 (0 : Fin 1).val (x ω) (a ω) (x v) (a v) := by
  exact past_preserved s₀ x a π hr 0 0 ω z

theorem later_past_query (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π)
    (ω : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2)) (z : Fin 2) :
    let v := Function.update ω (rowAddress (x ω) (a ω) (3 : Fin 4) (2 : Fin 3)) z
    pastAgrees 3 (3 : Fin 4).val (x ω) (a ω) (x v) (a v) := by
  exact past_preserved s₀ x a π hr 3 2 ω z

theorem first_before_query (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) (z : Fin 1) :
    let v := Function.update ω (rowAddress (x ω) (a ω) (0 : Fin 1) (0 : Fin 1)) z
    pastAgrees 1 (0 : Fin 1).val (x ω) (a ω) (x v) (a v) ∧
    (∀ l < 1, π ω (0 : Fin 1).val l = π v (0 : Fin 1).val l) ∧
    (∀ j < (0 : Fin 1).val, x ω (0 : Fin 1).val j = x v (0 : Fin 1).val j ∧ a ω (0 : Fin 1).val j = a v (0 : Fin 1).val j ∧
      x ω (0 : Fin 1).val (j+1) = x v (0 : Fin 1).val (j+1)) ∧
    x ω (0 : Fin 1).val (0 : Fin 1).val = x v (0 : Fin 1).val (0 : Fin 1).val ∧ a ω (0 : Fin 1).val (0 : Fin 1).val = a v (0 : Fin 1).val (0 : Fin 1).val := by
  exact decision_preserved s₀ x a π hr 0 0 ω z

theorem later_before_query (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π)
    (ω : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2)) (z : Fin 2) :
    let v := Function.update ω (rowAddress (x ω) (a ω) (3 : Fin 4) (2 : Fin 3)) z
    pastAgrees 3 (3 : Fin 4).val (x ω) (a ω) (x v) (a v) ∧
    (∀ l < 3, π ω (3 : Fin 4).val l = π v (3 : Fin 4).val l) ∧
    (∀ j < (2 : Fin 3).val, x ω (3 : Fin 4).val j = x v (3 : Fin 4).val j ∧ a ω (3 : Fin 4).val j = a v (3 : Fin 4).val j ∧
      x ω (3 : Fin 4).val (j+1) = x v (3 : Fin 4).val (j+1)) ∧
    x ω (3 : Fin 4).val (2 : Fin 3).val = x v (3 : Fin 4).val (2 : Fin 3).val ∧ a ω (3 : Fin 4).val (2 : Fin 3).val = a v (3 : Fin 4).val (2 : Fin 3).val := by
  exact decision_preserved s₀ x a π hr 3 2 ω z

theorem first_recompute_query (s₀ : Fin 1)
    (x : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (a : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1)
    (π : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1) → ℕ → ℕ → Fin 1 → Fin 1)
    (hr : tableExecution s₀ x a π)
    (ω : ((Fin 1 × (Fin 1 × Fin 1) × Fin 1) → Fin 1)) (z : Fin 1) :
    let v := Function.update ω (rowAddress (x ω) (a ω) (0 : Fin 1) (0 : Fin 1)) z
    rowAddress (x v) (a v) (0 : Fin 1) (0 : Fin 1) = rowAddress (x ω) (a ω) (0 : Fin 1) (0 : Fin 1) := by
  exact address_preserved s₀ x a π hr 0 0 ω z

theorem later_recompute_query (s₀ : Fin 2)
    (x : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2)
    (a : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 3)
    (π : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2) → ℕ → ℕ → Fin 2 → Fin 3)
    (hr : tableExecution s₀ x a π)
    (ω : ((Fin 3 × (Fin 2 × Fin 3) × Fin 4) → Fin 2)) (z : Fin 2) :
    let v := Function.update ω (rowAddress (x ω) (a ω) (3 : Fin 4) (2 : Fin 3)) z
    rowAddress (x v) (a v) (3 : Fin 4) (2 : Fin 3) = rowAddress (x ω) (a ω) (3 : Fin 4) (2 : Fin 3) := by
  exact address_preserved s₀ x a π hr 3 2 ω z

end Tests.TableHistoryCanary
