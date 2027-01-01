import BanditRLProof.RL.VisitAddress
import Tests.ProductSelection

namespace Tests.VisitAddressCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.ProductSelectionCanary

theorem first_visit_query (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) :
    stageVisits x a 0 0 (x 0 0,a 0 0) < stageVisits x a 0 1 (x 0 0,a 0 0) := by
  exact later_visit_strict x a 0 0 1 (by decide)

theorem later_visit_query (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 3) :
    stageVisits x a 2 2 (x 2 2,a 2 2) < stageVisits x a 2 5 (x 2 2,a 2 2) := by
  exact later_visit_strict x a 2 2 5 (by decide)

theorem first_index_query (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1)
    (y : ℕ → ℕ → Fin 1) (b : ℕ → ℕ → Fin 1)
    (hs : ∀ j ≤ (0 : Fin 1).val, (x j (0 : Fin 1).val,a j (0 : Fin 1).val) = (y j (0 : Fin 1).val,b j (0 : Fin 1).val)) :
    rowAddress x a (0 : Fin 1) (0 : Fin 1) = rowAddress y b (0 : Fin 1) (0 : Fin 1) := by
  exact address_agrees x a y b 0 0 hs

theorem later_index_query (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 3)
    (y : ℕ → ℕ → Fin 2) (b : ℕ → ℕ → Fin 3)
    (hs : ∀ j ≤ (3 : Fin 4).val, (x j (2 : Fin 3).val,a j (2 : Fin 3).val) = (y j (2 : Fin 3).val,b j (2 : Fin 3).val)) :
    rowAddress x a (3 : Fin 4) (2 : Fin 3) = rowAddress y b (3 : Fin 4) (2 : Fin 3) := by
  exact address_agrees x a y b 3 2 hs

theorem first_unique_query (x : ℕ → ℕ → Fin 1) (a : ℕ → ℕ → Fin 1) :
    Function.Injective (fun t : Fin 1 × Fin 1 => rowAddress x a t.1 t.2) := by
  exact address_injective (H:=1) (K:=1) x a

theorem later_unique_query (x : ℕ → ℕ → Fin 2) (a : ℕ → ℕ → Fin 3) :
    Function.Injective (fun t : Fin 4 × Fin 3 => rowAddress x a t.1 t.2) := by
  exact address_injective (H:=3) (K:=4) x a

end Tests.VisitAddressCanary
