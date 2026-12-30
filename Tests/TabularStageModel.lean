import BanditRLProof.RL.TabularStageModel
import Tests.StageVisits

namespace Tests.TabularStageModelCanary

open Finset BanditRLProof.RL.TabularExploration
open Tests.StageVisitsCanary

local notation "TraceXB" => (fun i h : ℕ => ite (h = 0 ∨ i = 1) (0 : Fin 2) 1)
local notation "TraceActB" => (fun i _ : ℕ => ite (i = 2) (1 : Fin 2) 0)

theorem signed_fill :
    stageModel TraceXB TraceActB 1 1 (0,0) (fun _ => -3) 0 = -3 := by
  rw [(stage_unvisited TraceXB TraceActB 1 1 (0,0) _ (by decide)).1]

theorem empty_next : stageTransitions TraceXB TraceActB 1 1 (0,0) 1 = 0 :=
  (stage_unvisited TraceXB TraceActB 1 1 (0,0) (fun _ => 0) (by decide)).2 1

theorem half_each (q : Fin 2 → ℝ) :
    stageModel TraceXB TraceActB 0 2 (0,0) q 0 = 1/2 := by
  rw [stage_observed _ _ _ _ _ _ (by decide), first_two, transitions_second]
  norm_num

theorem prob_one (q : Fin 2 → ℝ) :
    stageModel TraceXB TraceActB 0 1 (0,0) q 1 = 1 := by
  rw [stage_observed _ _ _ _ _ _ (by decide), transitions_first,
    show stageVisits TraceXB TraceActB 0 1 (0,0) = 1 by decide]
  norm_num

theorem uniform_fill : ∑ z, stageModel TraceXB TraceActB 0 0 (1,1) (fun _ => 1/2) z = 1 :=
  (stage_stochastic TraceXB TraceActB 0 0 (1,1) (fun _ => 1/2) (by intro; norm_num)
    (by norm_num)).2

theorem observed_nonneg :
    0 ≤ stageModel TraceXB TraceActB 0 3 (0,1) (fun _ => 1/2) 0 :=
  (stage_stochastic TraceXB TraceActB 0 3 (0,1) (fun _ => 1/2) (by intro; norm_num)
    (by norm_num)).1 0

end Tests.TabularStageModelCanary
