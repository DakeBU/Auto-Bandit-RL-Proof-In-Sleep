import BanditRLProof.RL.RealizedFeasibility
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Algorithm 8 and the final comparison, pp. 99 and 107.
Choose a round by its sum of absolute empirical errors and bound its true sum.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Sum of absolute empirical errors for a round evaluated on its own candidate. -/
def selfEstimate {G : Type*} (H : ℕ) (e : ℕ → ℕ → G → ℝ)
    (f : ℕ → G) (t : ℕ) : ℝ :=
  ∑ h ∈ Finset.range H, |e t h (f t)|

/-- Sum of absolute population errors for a candidate used in both arguments. -/
def diagonalSum {G : Type*} (H : ℕ) (E : ℕ → G → G → ℝ) (g : G) : ℝ :=
  ∑ h ∈ Finset.range H, |E h g g|

theorem diagonal_comparison {G : Type*} {H T : ℕ} {ε : ℝ} {e : ℕ → ℕ → G → ℝ}
    {E : ℕ → G → G → ℝ} {f : ℕ → G} (ha : accurate H T ε e E f) (t : ℕ) (ht : t < T) :
    |selfEstimate H e f t - diagonalSum H E (f t)| ≤ H*ε := by
  unfold selfEstimate diagonalSum
  rw [← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _h ∈ Finset.range H, ε := by
      apply Finset.sum_le_sum
      intro h hh
      exact (abs_abs_sub_abs_le _ _).trans (ha t ht h (Finset.mem_range.mp hh) (f t))
    _ = _ := by simp

theorem recommended_round :
  ∀ {G : Type*} (H T : ℕ) (ε : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G), 0 < T →
    let best := fun t => t < T ∧ ∀ j < T, selfEstimate H e f t ≤ selfEstimate H e f j
    (∃ t, best t) ∧ (accurate H T ε e E f →
    ∀ t, best t → ∀ j < T, diagonalSum H E (f t) ≤ diagonalSum H E (f j) + 2*H*ε) := by
  intro G H T ε e E f hT best
  refine ⟨?_,?_⟩
  · obtain ⟨t,ht,hb⟩ := Finset.exists_min_image (Finset.range T) (selfEstimate H e f)
      ⟨0,Finset.mem_range.mpr hT⟩
    exact ⟨t,Finset.mem_range.mp ht,fun j hj => hb j (Finset.mem_range.mpr hj)⟩
  · intro ha t ht j hj
    have h1 := (abs_le.mp (diagonal_comparison ha t ht.1)).1
    have h2 := (abs_le.mp (diagonal_comparison ha j hj)).2
    linarith [ht.2 j hj]

end BanditRLProof.RL.BellmanRank
