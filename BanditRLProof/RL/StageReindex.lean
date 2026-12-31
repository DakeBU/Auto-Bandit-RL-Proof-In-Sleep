import BanditRLProof.RL.TabularStageModel

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79.
Group visits to one pair by their prior counts and sum their inverse square root costs.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem stage_reindex {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) (f : ℕ → ℝ) :
    (∑ i ∈ range k, if (x i h, a i h) = p then f (stageVisits x a h i p) else 0) =
      ∑ j ∈ range (stageVisits x a h k p), f j := by
  exact sum_selected_pullCount (fun i => (x i h, a i h)) p f k

theorem stage_partition {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (f : ℕ → ℝ) :
    (∑ i ∈ range k, f (stageVisits x a h i (x i h, a i h))) =
      ∑ p, ∑ j ∈ range (stageVisits x a h k p), f j := by
  simp_rw [← stage_reindex x a h k _ f]
  rw [sum_comm (s := univ)]
  simp

theorem stage_pair_bound {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) :
    (∑ i ∈ range k, if (x i h, a i h) = p then
      1 / Real.sqrt ((stageVisits x a h i p : ℝ) + 1) else 0) ≤
        2 * Real.sqrt (stageVisits x a h k p) := by
  refine (stage_reindex x a h k p (fun j => 1 / Real.sqrt ((j : ℝ) + 1))).le.trans ?_
  simpa using Tsallis.sum_range_one_div_sqrt_natSucc_le_two_sqrt (stageVisits x a h k p)

end BanditRLProof.RL.TabularExploration
