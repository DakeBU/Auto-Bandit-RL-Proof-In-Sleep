import BanditRLProof.RL.VisitPrefix

namespace Tests.VisitPrefixCanary

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory BanditRLProof.RL.TabularExploration

local notation "TraceA" => (fun _ _ : ℕ => (0 : Fin 1))
local notation "BitsX" => (fun k h : ℕ => ite (h = 0) (0 : Fin 2) (ite (k = 0) 1 0))
local notation "BitsR" => (fun (_ : ℕ) (_ : Fin 2 × Fin 1) (i : ℕ) => ite (i = 0) (1 : Fin 2) 0)

theorem visits_before_start :
    stageVisits BitsX TraceA 0 0 (0,0) = 0 :=
  Nat.eq_zero_of_le_zero (stage_visits_le BitsX TraceA 0 0 (0,0))

theorem visits_through_two :
    stageVisits BitsX TraceA 0 2 (0,0) ≤ 2 :=
  stage_visits_le BitsX TraceA 0 2 (0,0)

theorem first_bit_count :
    stageTransitions BitsX TraceA 0 1 (0,0) 1 = 1 := by
  have hr : readsRows 1 3 BitsR BitsX TraceA := by
    intro h hh k hk
    interval_cases h
    interval_cases k <;> decide
  rw [prefix_counts 1 3 BitsR BitsX TraceA hr 0 1 (by decide) (by decide)]
  decide

theorem last_prefix_count :
    stageTransitions BitsX TraceA 0 3 (0,0) 0 = 2 := by
  have hr : readsRows 1 3 BitsR BitsX TraceA := by
    intro h hh k hk
    interval_cases h
    interval_cases k <;> decide
  rw [prefix_counts 1 3 BitsR BitsX TraceA hr 0 3 (by decide) le_rfl]
  decide

theorem first_bit_row :
    stageModel BitsX TraceA 0 1 (0,0) (fun _ => 0) 1 = 1 := by
  have hr : readsRows 1 3 BitsR BitsX TraceA := by
    intro h hh k hk
    interval_cases h
    interval_cases k <;> decide
  rw [prefix_rows 1 3 BitsR BitsX TraceA hr 0 1 (by decide) (by decide) _ (by decide)]
  norm_num [streamWeight,stageVisits,pullCount]

theorem mixed_bit_row (q : Fin 2 → ℝ) :
    stageModel BitsX TraceA 0 2 (0,0) q 0 = 1/2 := by
  have hr : readsRows 1 3 BitsR BitsX TraceA := by
    intro h hh k hk
    interval_cases h
    interval_cases k <;> decide
  rw [prefix_rows 1 3 BitsR BitsX TraceA hr 0 2 (by decide) (by decide) _ (by decide)]
  norm_num [streamWeight,stageVisits,pullCount,sum_range_succ]

theorem two_draws :
    (DiscountedRL.empiricalRow (fun i : Fin 2 => BitsR 0 (0,0) i.val)).real {1} = 1/2 := by
  rw [← stream_fraction (BitsR 0 (0,0)) 2 1]
  norm_num [streamWeight,sum_range_succ]

theorem three_draws :
    (DiscountedRL.empiricalRow (fun i : Fin 3 => BitsR 0 (0,0) i.val)).real {0} = 2/3 := by
  rw [← stream_fraction (BitsR 0 (0,0)) 3 0]
  norm_num [streamWeight,sum_range_succ]

end Tests.VisitPrefixCanary
