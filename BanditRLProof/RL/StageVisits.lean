import BanditRLProof.PullCountReindex
import BanditRLProof.PullCountDecomposition
import BanditRLProof.TsallisSqrtScheduleSelfBoundingOptimization
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79.
Count visits and their successors separately at each stage using only earlier episodes.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def stageVisits {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) : ℕ :=
  pullCount (fun i => (x i h, a i h)) p k

def stageTransitions {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (z : Fin S) : ℕ :=
  pullCount (fun i => ((x i h, a i h), x i (h+1))) (p,z) k

theorem stage_visits_eq {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) :
    stageVisits x a h k p = ∑ i ∈ range k, if (x i h, a i h) = p then 1 else 0 := by
  simp [stageVisits, pullCount_eq_finset_filter_card]

theorem stage_transitions_eq {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (z : Fin S) :
    stageTransitions x a h k p z =
      ∑ i ∈ range k, if ((x i h, a i h), x i (h+1)) = (p,z) then 1 else 0 := by
  simp [stageTransitions, pullCount_eq_finset_filter_card]

theorem stage_advance {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (z : Fin S) :
    stageVisits x a h (k+1) p = stageVisits x a h k p +
        (if (x k h, a k h) = p then 1 else 0) ∧
    stageTransitions x a h (k+1) p z = stageTransitions x a h k p z +
        (if ((x k h, a k h), x k (h+1)) = (p,z) then 1 else 0) := by
  simp only [stage_visits_eq, stage_transitions_eq, sum_range_succ, and_self]

theorem stage_row_sum {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) :
    (∑ z, stageTransitions x a h k p z) = stageVisits x a h k p := by
  simp_rw [stage_transitions_eq]
  rw [sum_comm, stage_visits_eq]
  refine sum_congr rfl fun i _ => ?_
  by_cases hp : (x i h, a i h) = p <;> simp [Prod.mk.injEq, hp]

end BanditRLProof.RL.TabularExploration
