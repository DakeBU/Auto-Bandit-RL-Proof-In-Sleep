import BanditRLProof.RL.TabularStagePotential
import Tests.StageVisits
import Tests.TabularStageModel
import Tests.StageReindex

namespace Tests.TabularStagePotentialCanary

open Finset BanditRLProof.RL.TabularExploration
open Tests.StageVisitsCanary
open Tests.TabularStageModelCanary
open Tests.StageReindexCanary

local notation "TraceXD" => (fun i h : ℕ => ite (h = 0 ∨ i = 1) (0 : Fin 2) 1)
local notation "TraceActD" => (fun i _ : ℕ => ite (i = 2) (1 : Fin 2) 0)

theorem total_three : ∑ p, stageVisits TraceXD TraceActD 0 3 p = 3 :=
  stage_total TraceXD TraceActD 0 3

theorem total_empty : ∑ p, stageVisits TraceXD TraceActD 5 0 p = 0 :=
  stage_total TraceXD TraceActD 5 0

theorem roots_two :
    (∑ p, Real.sqrt (stageVisits TraceXD TraceActD 1 2 p)) ≤ Real.sqrt 8 := by
  convert stage_cauchy TraceXD TraceActD 1 2 using 1
  norm_num

theorem stage_first :
    (∑ i ∈ range 1, 1 / Real.sqrt ((stageVisits TraceXD TraceActD 0 i
      (TraceXD i 0, TraceActD i 0):ℝ) + 1)) ≤ 2 * Real.sqrt (2 * 2 * 1) := by
  simpa only [Nat.cast_one, Nat.cast_ofNat] using stage_potential TraceXD TraceActD 0 1

theorem no_stages (K : ℕ) : (∑ _k ∈ range K, (0:ℝ)) ≤ 0 := by
  simpa only [range_zero, sum_empty, Nat.cast_zero, mul_zero, zero_mul]
    using lemma_6_6 TraceXD TraceActD 0 K

theorem no_episodes (H : ℕ) :
    (∑ k ∈ range 0, ∑ h ∈ range H, 1 / Real.sqrt ((stageVisits TraceXD TraceActD h k
      (TraceXD k h, TraceActD k h):ℝ) + 1)) ≤ 0 := by
  have hb := lemma_6_6 TraceXD TraceActD H 0
  rw [Nat.cast_zero, mul_zero, Real.sqrt_zero, mul_zero] at hb
  exact hb

theorem first_episode (H : ℕ) :
    (∑ h ∈ range H, 1 / Real.sqrt ((stageVisits TraceXD TraceActD h 0
      (TraceXD 0 h, TraceActD 0 h):ℝ) + 1)) ≤ 2 * H * Real.sqrt (2 * 2 * 1) := by
  simpa only [sum_range_one, Nat.cast_one, Nat.cast_ofNat] using lemma_6_6 TraceXD TraceActD H 1

theorem two_by_three :
    (∑ k ∈ range 3, ∑ h ∈ range 2, 1 / Real.sqrt ((stageVisits TraceXD TraceActD h k
      (TraceXD k h, TraceActD k h):ℝ) + 1)) ≤ 2 * 2 * Real.sqrt (2 * 2 * 3) := by
  simpa only [Nat.cast_ofNat] using lemma_6_6 TraceXD TraceActD 2 3

end Tests.TabularStagePotentialCanary
