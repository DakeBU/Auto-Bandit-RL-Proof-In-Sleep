import BanditRLProof.RL.TabularBackup

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-78.
Choose a maximizing action before clipping and check how clipping can introduce a tie.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def tabularGreedy {S A : ℕ} [NeZero A] (q : Fin S × Fin A → ℝ) (s : Fin S) : Fin A :=
  Classical.choose (Finite.exists_max fun a => q (s,a))

theorem tabular_greedy_max {S A : ℕ} [NeZero A] (q : Fin S × Fin A → ℝ) (s : Fin S) (a : Fin A) :
    q (s,a) ≤ q (s,tabularGreedy q s) := by
  exact Classical.choose_spec (Finite.exists_max fun u => q (s,u)) a

theorem tabular_greedy_value {S A : ℕ} [NeZero A] (n : ℕ) (q : Fin S × Fin A → ℝ) (s : Fin S) :
    tabularV n q s = min (n:ℝ) (q (s,tabularGreedy q s)) := by
  have he : envelope q s = q (s,tabularGreedy q s) := by
    apply le_antisymm
    · exact ciSup_le fun a => tabular_greedy_max q s a
    · exact le_ciSup (Set.finite_range (fun a => q (s,a))).bddAbove _
  rw [tabularV, he]

theorem clipping_tie :
    ∃ q : Fin 1 × Fin 2 → ℝ, tabularV 1 q 0 = 1 ∧
      min (1:ℝ) (q (0,0)) = min (1:ℝ) (q (0,1)) ∧ q (0,0) < q (0,1) ∧
      tabularGreedy q 0 = 1 := by
  let q : Fin 1 × Fin 2 → ℝ := fun p => 1 + (p.2.val:ℝ)
  have hs : tabularGreedy q 0 = 1 := by
    have hb := tabular_greedy_max q 0 1
    generalize tabularGreedy q 0 = j at hb ⊢
    by_contra hj
    have hz : j = 0 := by omega
    rw [hz] at hb
    norm_num [q] at hb
  refine ⟨q, ?_, ?_, ?_, hs⟩
  · rw [tabular_greedy_value, hs]
    norm_num [q]
  · norm_num [q]
  · norm_num [q]

end BanditRLProof.RL.TabularExploration
