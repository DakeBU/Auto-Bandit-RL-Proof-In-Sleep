import BanditRLProof.RL.StageReindex
import Tests.StageVisits
import Tests.TabularStageModel

namespace Tests.StageReindexCanary

open Finset BanditRLProof.RL.TabularExploration
open Tests.StageVisitsCanary
open Tests.TabularStageModelCanary

local notation "TraceXC" => (fun i h : ℕ => ite (h = 0 ∨ i = 1) (0 : Fin 2) 1)
local notation "TraceActC" => (fun i _ : ℕ => ite (i = 2) (1 : Fin 2) 0)

theorem signed_cost :
    (∑ i ∈ range 2, if (TraceXC i 0, TraceActC i 0) = (0,0) then
      -(stageVisits TraceXC TraceActC 0 i (0,0) : ℝ) else 0) = -1 := by
  refine (stage_reindex TraceXC TraceActC 0 2 (0,0) (fun j => -(j:ℝ))).trans ?_
  rw [first_two]
  norm_num [sum_range_succ]

theorem no_cost (f : ℕ → ℝ) :
    (∑ i ∈ range 2, if (TraceXC i 0, TraceActC i 0) = (1,1) then
      f (stageVisits TraceXC TraceActC 0 i (1,1)) else 0) = 0 := by
  refine (stage_reindex TraceXC TraceActC 0 2 (1,1) f).trans ?_
  rw [show stageVisits TraceXC TraceActC 0 2 (1,1) = 0 by decide]
  simp

theorem first_weight (f : ℕ → ℝ) :
    (∑ p, ∑ j ∈ range (stageVisits TraceXC TraceActC 0 1 p), f j) = f 0 := by
  rw [← stage_partition]
  simp [stage_visits_eq]

theorem partition_three :
    (∑ p, ∑ _j ∈ range (stageVisits TraceXC TraceActC 0 3 p), (-2:ℝ)) = -6 := by
  refine (stage_partition TraceXC TraceActC 0 3 (fun _ => -2)).symm.trans ?_
  norm_num

theorem repeated_pair :
    (∑ i ∈ range 2, if (TraceXC i 0, TraceActC i 0) = (0,0) then
      1 / Real.sqrt ((stageVisits TraceXC TraceActC 0 i (0,0):ℝ) + 1) else 0) ≤
      2 * Real.sqrt 2 := by
  simpa only [first_two, Nat.cast_ofNat] using stage_pair_bound TraceXC TraceActC 0 2 (0,0)

theorem absent_bound :
    (∑ i ∈ range 2, if (TraceXC i 0, TraceActC i 0) = (1,0) then
      1 / Real.sqrt ((stageVisits TraceXC TraceActC 0 i (1,0):ℝ) + 1) else 0) ≤ 0 := by
  have hz : stageVisits TraceXC TraceActC 0 2 (1,0) = 0 := by decide
  have hb := stage_pair_bound TraceXC TraceActC 0 2 (1,0)
  rw [hz, Nat.cast_zero, Real.sqrt_zero, mul_zero] at hb
  exact hb

end Tests.StageReindexCanary
