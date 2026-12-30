import BanditRLProof.RL.StageVisits

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79.
Form empirical transition probabilities and verify the arbitrary distribution used at zero visits.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def stageModel {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (q : Fin S → ℝ) (z : Fin S) : ℝ :=
  if stageVisits x a h k p = 0 then q z
  else (stageTransitions x a h k p z : ℝ) / stageVisits x a h k p

theorem stage_unvisited {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (q : Fin S → ℝ)
    (hn : stageVisits x a h k p = 0) :
    stageModel x a h k p q = q ∧ ∀ z, stageTransitions x a h k p z = 0 := by
  refine ⟨by funext z; simp [stageModel, hn], fun z => ?_⟩
  rw [← stage_row_sum] at hn
  exact (sum_eq_zero_iff_of_nonneg fun _ _ => Nat.zero_le _).mp hn z (mem_univ _)

theorem stage_observed {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (q : Fin S → ℝ)
    (hn : 0 < stageVisits x a h k p) (z : Fin S) :
    stageModel x a h k p q z =
      (stageTransitions x a h k p z : ℝ) / stageVisits x a h k p := by
  simp [stageModel, ne_of_gt hn]

theorem stage_stochastic {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (q : Fin S → ℝ)
    (hn : ∀ z, 0 ≤ q z) (hu : ∑ z, q z = 1) :
    (∀ z, 0 ≤ stageModel x a h k p q z) ∧ ∑ z, stageModel x a h k p q z = 1 := by
  by_cases hz : stageVisits x a h k p = 0
  · rw [(stage_unvisited x a h k p q hz).1]
    exact ⟨hn, hu⟩
  have hp := Nat.pos_of_ne_zero hz
  simp_rw [stage_observed x a h k p q hp]
  refine ⟨fun _ => by positivity, ?_⟩
  rw [← sum_div, ← Nat.cast_sum, stage_row_sum]
  exact div_self (by positivity)

end BanditRLProof.RL.TabularExploration
