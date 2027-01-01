import BanditRLProof.RL.StageVisits

namespace Tests.StageVisitsCanary

open Finset BanditRLProof.RL.TabularExploration

local notation "TraceXA" => (fun i h : ℕ => ite (h = 0 ∨ i = 1) (0 : Fin 2) 1)
local notation "TraceActA" => (fun i _ : ℕ => ite (i = 2) (1 : Fin 2) 0)

theorem visits_at_start : stageVisits TraceXA TraceActA 0 0 (0,0) = 0 := by
  rw [stage_visits_eq]
  simp

theorem first_two : stageVisits TraceXA TraceActA 0 2 (0,0) = 2 := by
  decide

theorem first_two_later : stageVisits TraceXA TraceActA 1 2 (0,0) = 1 := by
  decide

theorem transitions_first : stageTransitions TraceXA TraceActA 0 1 (0,0) 1 = 1 := by
  rw [stage_transitions_eq, sum_range_one]
  decide

theorem transitions_second : stageTransitions TraceXA TraceActA 0 2 (0,0) 0 = 1 := by
  decide

theorem skip_other_action :
    stageVisits TraceXA TraceActA 0 3 (0,0) = stageVisits TraceXA TraceActA 0 2 (0,0) := by
  simpa using (stage_advance TraceXA TraceActA 0 2 (0,0) 0).1

theorem step_other_action :
    stageTransitions TraceXA TraceActA 0 3 (0,1) 1 =
      stageTransitions TraceXA TraceActA 0 2 (0,1) 1 + 1 := by
  simpa using (stage_advance TraceXA TraceActA 0 2 (0,1) 1).2

theorem row_two : ∑ z, stageTransitions TraceXA TraceActA 0 2 (0,0) z = 2 :=
  (stage_row_sum TraceXA TraceActA 0 2 (0,0)).trans first_two

end Tests.StageVisitsCanary
