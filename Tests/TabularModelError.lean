import BanditRLProof.RL.TabularModelError
import Tests.TabularRollout
import Tests.TabularCalendar

namespace Tests.TabularModelErrorCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.TabularRolloutCanary
open Tests.TabularCalendarCanary

local notation "GapP" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) (_ : Fin 1) => (1 : ℝ))
local notation "GapB" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) => (0 : ℝ))
local notation "GapAct" => (fun (_ : ℕ) (_ : Fin 1) => (0 : Fin 1))
local notation "GapHp" => (fun _ : ℕ => (measurable_const : Measurable (fun _ : Fin 1 => (0 : Fin 1))))

theorem one_last_charge (M : Model (Fin 1) (Fin 1)) :
    modelCharge M 1 GapB GapP 0 (0,0) = GapB 0 (0,0) :=
  charge_last M 1 GapB GapP 0 rfl (0,0)

theorem mid_last_charge (M : Model (Fin 1) (Fin 1)) :
    modelCharge M 3 (fun _ _ => 2) GapP 2 (0,0) = 2 :=
  charge_last M 3 (fun _ _ => 2) GapP 2 rfl (0,0)

theorem one_with_error (M : Model (Fin 1) (Fin 1)) :
    calendarValue M 1 GapB GapP 0 0 ≤ M.r 0 (0,0) + modelCharge M 1 GapB GapP 0 (0,0) +
      ∫ z, calendarValue M 1 GapB GapP 1 z ∂M.P 0 (0,0) :=
  charge_gap M 1 GapB GapP 0 (by decide) 0 0 (by intro a; rw [Subsingleton.elim a 0])

theorem mid_with_error (M : Model (Fin 1) (Fin 1)) :
    calendarValue M 3 (fun _ _ => 2) GapP 1 0 ≤ M.r 1 (0,0) + modelCharge M 3 (fun _ _ => 2) GapP 1 (0,0) +
      ∫ z, calendarValue M 3 (fun _ _ => 2) GapP 2 z ∂M.P 1 (0,0) :=
  charge_gap M 3 (fun _ _ => 2) GapP 1 (by decide) 0 0 (by intro a; rw [Subsingleton.elim a 0])

theorem one_less_return (M : Model (Fin 1) (Fin 1)) :
    M.r 0 (0,0) - RL.BellmanRank.returnAt M 1 GapAct GapHp 0 0 ≤ 0 +
      ∫ z, (0:ℝ) - RL.BellmanRank.returnAt M 1 GapAct GapHp 1 z ∂M.P 0 (0,0) :=
  policy_subtract M 1 GapAct GapHp 0 (by decide) 0 _ _ (fun _ => 0)
    (by simp)

theorem mid_less_return (M : Model (Fin 1) (Fin 1)) :
    M.r 1 (0,0) - RL.BellmanRank.returnAt M 3 GapAct GapHp 1 0 ≤ 2 +
      ∫ z, (0:ℝ) - RL.BellmanRank.returnAt M 3 GapAct GapHp 2 z ∂M.P 1 (0,0) :=
  policy_subtract M 3 GapAct GapHp 1 (by decide) 0 _ _ (fun _ => 0)
    (by norm_num)

theorem one_delta (M : Model (Fin 1) (Fin 1)) :
    calendarValue M 1 GapB GapP 0 0 - RL.BellmanRank.returnAt M 1 GapAct GapHp 0 0 ≤ modelCharge M 1 GapB GapP 0 (0,0) +
      ∫ z, calendarValue M 1 GapB GapP 1 z - RL.BellmanRank.returnAt M 1 GapAct GapHp 1 z ∂M.P 0 (0,0) :=
  calendar_step M 1 GapB GapP GapAct GapHp 0 (by decide) 0 (by intro a; rw [Subsingleton.elim a 0])

theorem mid_delta (M : Model (Fin 1) (Fin 1)) :
    calendarValue M 3 (fun _ _ => 2) GapP 1 0 - RL.BellmanRank.returnAt M 3 GapAct GapHp 1 0 ≤ modelCharge M 3 (fun _ _ => 2) GapP 1 (0,0) +
      ∫ z, calendarValue M 3 (fun _ _ => 2) GapP 2 z - RL.BellmanRank.returnAt M 3 GapAct GapHp 2 z ∂M.P 1 (0,0) :=
  calendar_step M 3 (fun _ _ => 2) GapP GapAct GapHp 1 (by decide) 0 (by intro a; rw [Subsingleton.elim a 0])

end Tests.TabularModelErrorCanary
