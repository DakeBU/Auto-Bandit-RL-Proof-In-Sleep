import BanditRLProof.RL.RealizedFeasibility
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. The estimate preceding (8.4), p. 106. Control the squared
population errors of every candidate surviving at the current round.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem square_transfer (a b ε : ℝ) (he : |a-b| ≤ ε) :
    b^2 ≤ 2*a^2 + 2*ε^2 := by
  have h : (a-b)^2 ≤ ε^2 := sq_le_sq.mpr (he.trans (le_abs_self _))
  nlinarith [sq_nonneg (2*a-b)]

theorem history_squares :
  ∀ {G : Type*} (H T : ℕ) (ε : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G),
    accurate H T ε e E f →
    ∀ t ≤ T, ∀ g ∈ survivors H (Real.sqrt T * ε) e t, ∀ h < H,
      ∑ i ∈ Finset.range t, (E h (f i) g)^2 ≤ 4*T*ε^2 := by
  intro G H T ε e E f ha t ht g hg h hh
  have he := hg h hh
  rw [radius_sq] at he
  have hi : (t:ℝ) * ε^2 ≤ T * ε^2 :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast ht) (sq_nonneg _)
  calc
    _ ≤ ∑ i ∈ Finset.range t, (2 * (e i h g)^2 + 2*ε^2) := by
      apply Finset.sum_le_sum
      intro i hx
      exact square_transfer _ _ _ (ha i ((Finset.mem_range.mp hx).trans_le ht) h hh g)
    _ ≤ _ := by
      rw [Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_const,Finset.card_range,nsmul_eq_mul]
      linarith

end BanditRLProof.RL.BellmanRank
