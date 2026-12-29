import BanditRLProof.RL.EliminationSet
import Mathlib.Data.Real.Sqrt

/-!
Agarwal et al., June 27, 2026. Lemma 8.15, p. 105. A zero error column survives the
strict history tests on the simultaneous accuracy event.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Uniform closeness of estimated and population errors on the given sequence. -/
def accurate {G : Type*} (H T : ℕ) (ε : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G) : Prop :=
  ∀ t < T, ∀ h < H, ∀ g, |e t h g - E h (f t) g| ≤ ε

theorem radius_sq (T : ℕ) (ε : ℝ) : (Real.sqrt T * ε)^2 = T * ε^2 := by
  rw [mul_pow,Real.sq_sqrt (Nat.cast_nonneg _)]

theorem realized_feasible :
  ∀ {G : Type*} (H T : ℕ) (ε : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G) (z : G),
    accurate H T ε e E f → (∀ h < H, ∀ g, E h g z = 0) →
    ∀ t ≤ T, z ∈ survivors H (Real.sqrt T * ε) e t := by
  intro G H T ε e E f z ha hz t ht h hh
  calc
    _ ≤ ∑ _i ∈ Finset.range t, ε^2 := by
      apply Finset.sum_le_sum
      intro i hi
      have hu := ha i ((Finset.mem_range.mp hi).trans_le ht) h hh z
      rw [hz h hh,sub_zero] at hu
      exact sq_le_sq.mpr (hu.trans (le_abs_self _))
    _ = t * ε^2 := by simp
    _ ≤ T * ε^2 := mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)
    _ = _ := (radius_sq T ε).symm

end BanditRLProof.RL.BellmanRank
