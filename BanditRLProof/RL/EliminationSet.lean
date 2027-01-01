import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.NormNum

/-!
Agarwal et al., June 27, 2026. Algorithm 8, p. 99. Track a separate squared test at each
date and use only observations strictly before the round being chosen.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Candidates satisfying all stage tests on the strict prefix of rounds. -/
def survivors {G : Type*} (H : ℕ) (R : ℝ) (e : ℕ → ℕ → G → ℝ) (t : ℕ) : Set G :=
  {g | ∀ h < H, ∑ i ∈ Finset.range t, (e i h g)^2 ≤ R^2}

theorem prefix_sets :
  ∀ {G : Type*} (H : ℕ) (R : ℝ) (e : ℕ → ℕ → G → ℝ),
    survivors H R e 0 = Set.univ ∧
    (∀ i j, i ≤ j → survivors H R e j ⊆ survivors H R e i) ∧
    ∀ (e' : ℕ → ℕ → G → ℝ) (t : ℕ),
      (∀ i < t, ∀ h < H, ∀ g, e i h g = e' i h g) →
      survivors H R e t = survivors H R e' t := by
  intro G H R e
  refine ⟨?_,?_,?_⟩
  · ext g
    simp [survivors,sq_nonneg]
  · intro i j hij g hg h hh
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hij)
      (fun k _ _ => sq_nonneg (e k h g))).trans (hg h hh)
  · intro e' t he
    ext g
    apply forall_congr'
    intro h
    apply forall_congr'
    intro hh
    have hs : (∑ i ∈ Finset.range t, (e i h g)^2) =
        ∑ i ∈ Finset.range t, (e' i h g)^2 := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [he i (Finset.mem_range.mp hi) h hh g]
    rw [hs]

end BanditRLProof.RL.BellmanRank
