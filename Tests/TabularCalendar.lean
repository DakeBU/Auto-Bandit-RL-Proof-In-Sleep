import BanditRLProof.RL.TabularCalendar
import Tests.TabularRollout

namespace Tests.TabularCalendarCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration
open Tests.TabularRolloutCanary

local notation "BackM" => (Model.mk
  (fun _ => ProbabilityTheory.Kernel.deterministic (fun _ => (0 : Fin 1)) measurable_const)
  (fun _ => inferInstance) (fun _ _ => (1:ℝ)) (fun _ => measurable_const)
  (fun _ _ => And.intro zero_le_one le_rfl) : Model (Fin 1) (Fin 1))
local notation "BackP" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) (_ : Fin 1) => (1 : ℝ))
local notation "BackB" => (fun (_ : ℕ) (_ : Fin 1 × Fin 1) => (0 : ℝ))

theorem zero_calendar :
    calendarValue BackM 0 BackB BackP 0 0 = 0 :=
  calendar_end BackM 0 BackB BackP 0

theorem end_with_bonus :
    calendarValue BackM 3 (fun _ _ => 8) BackP 3 0 = 0 :=
  calendar_end BackM 3 (fun _ _ => 8) BackP 0

theorem first_date_max (M : Model (Fin 1) (Fin 2)) (u : Fin 2) :
    tabularQ (reverseData M 2).r (fun _ _ => 0) (fun _ _ _ => 1) 2 (0,u) ≤
      tabularQ (reverseData M 2).r (fun _ _ => 0) (fun _ _ _ => 1) 2
        (0,calendarAction M 2 (fun _ _ => 0) (fun _ _ _ => 1) 0 0) :=
  calendar_max M 2 (fun _ _ => 0) (fun _ _ _ => 1) 0 0 u

theorem later_date_max (M : Model (Fin 1) (Fin 2)) (u : Fin 2) :
    tabularQ (reverseData M 3).r (fun i _ => i) (fun _ _ _ => 1) 1 (0,u) ≤
      tabularQ (reverseData M 3).r (fun i _ => i) (fun _ _ _ => 1) 1
        (0,calendarAction M 3 (fun i _ => i) (fun _ _ _ => 1) 2 0) :=
  calendar_max M 3 (fun i _ => i) (fun _ _ _ => 1) 2 0 u

theorem last_clips :
    calendarValue BackM 3 (fun _ _ => 8) BackP 2 0 = 1 := by
  rw [calendar_cap BackM 3 _ _ 2 (by decide) 0 0 (by
    intro a; rw [Subsingleton.elim a 0])]
  norm_num [end_with_bonus]

theorem first_uncapped :
    calendarValue BackM 2 BackB (fun _ _ _ => 0) 0 0 = 1 := by
  rw [calendar_cap BackM 2 _ _ 0 (by decide) 0 0 (by
    intro a; rw [Subsingleton.elim a 0])]
  norm_num

end Tests.TabularCalendarCanary
