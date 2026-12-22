import BanditRLProof.RL.ComparatorError

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ComparatorErrorCanary

theorem empty_diagonal (e : ℕ → ℕ → Unit → ℝ)
    (E : ℕ → Unit → Unit → ℝ) (f : ℕ → Unit) :
    ∃ t < 2, diagonalSum 0 E (f t) ≤ 0 := by
  have hs := comparator_error 0 2 1 1 1 1 1 e E f (by decide) Nat.one_pos zero_lt_one
    (by simp) (by simp [accurate]) (by simp [survivors])
  simpa only [Nat.cast_zero,zero_mul] using hs

theorem first_iterate (e : ℕ → ℕ → Unit → ℝ)
    (E : ℕ → Unit → Unit → ℝ) (f : ℕ → Unit)
    (hf : ∃ X W : Unit → EuclideanSpace ℝ (Fin 1), factors (E 0) X W 1 1)
    (ha : accurate 1 1 0 e E f) :
    |E 0 (f 0) (f 0)| ≤ 1 := by
  obtain ⟨t,ht,hb⟩ := comparator_error 1 1 1 1 0 1 1 e E f Nat.one_pos Nat.one_pos
    zero_lt_one (by intro h hh; rwa [Nat.lt_one_iff.mp hh]) ha
    (by intro i hi; rw [Nat.lt_one_iff.mp hi]; intro h _; simp)
  rw [Nat.lt_one_iff.mp ht] at hb
  norm_num [diagonalSum,logAverage,logCost, Real.exp_log] at hb
  exact hb

end Tests.ComparatorErrorCanary
