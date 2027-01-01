import BanditRLProof.OnlineSignCount

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5 and Appendix A.17, pp. 54–55.
Count the upper tapes and match the opposite tail by complementation. A positive threshold makes the two sets disjoint.
-/

open Finset MeasureTheory ProbabilityTheory BanditRLProof.KLUCB BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineBinomial

def outerSigns (m q : ℕ) : Finset (Fin (2*m) → Bool) :=
  univ.filter fun w => 2*(q:ℝ) ≤ |∑ i, signedOutcome (w i)|

theorem upper_signs_card (m q : ℕ) :
    ((upperSigns m q).card:ℝ) = chooseTail (2*m) (m+q) := by
  let g := fun w : Fin (2*m) → Bool => (plusSet w).card
  have eq : upperSigns m q = univ.filter fun w => g w ∈ Icc (m+q) (2*m) := by
    ext w
    have bound : g w ≤ 2*m := by
      simpa using (plusSet w).card_le_univ
    rw [upper_signs_iff, mem_filter, mem_Icc]
    simp [g,show (plusSet w).card ≤ 2*m from bound]
  rw [eq, ← sum_card_fiberwise_eq_card_filter, Nat.cast_sum, chooseTail]
  exact sum_congr rfl fun k _ => congrArg Nat.cast (plus_set_count _ k)

theorem sign_sum_flip {n : ℕ} (w : Fin n → Bool) :
    (∑ i, signedOutcome (!w i)) = -∑ i, signedOutcome (w i) := by
  rw [← sum_neg_distrib]
  refine sum_congr rfl ?_
  intro i _
  cases h : w i <;> simp [signedOutcome]

theorem outer_signs_card (m q : ℕ) (hq : 0 < q) :
    (outerSigns m q).card = 2 * (upperSigns m q).card := by
  let below : Finset (Fin (2*m) → Bool) :=
    univ.filter fun w => 2*(q:ℝ) ≤ -∑ i, signedOutcome (w i)
  have eq : outerSigns m q = upperSigns m q ∪ below := by
    ext w
    simp only [outerSigns, upperSigns, below, mem_filter, mem_union, mem_univ, true_and, le_abs]
  have sep : Disjoint (upperSigns m q) below := by
    refine disjoint_left.mpr ?_
    intro w hw hy
    have hw' := (mem_filter.mp hw).2
    have hy' := (mem_filter.mp hy).2
    have pos : (0:ℝ) < q := by exact_mod_cast hq
    linarith
  have pair : (upperSigns m q).card = below.card := by
    refine card_bij' (fun w _ i => !w i) (fun w _ i => !w i) ?_ ?_ ?_ ?_
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, by rw [sign_sum_flip, neg_neg]; exact (mem_filter.mp hw).2⟩
    · intro w hw
      exact mem_filter.mpr ⟨mem_univ _, by rw [sign_sum_flip]; exact (mem_filter.mp hw).2⟩
    · intro w _
      funext i
      simp
    · intro w _
      funext i
      simp
  rw [eq, card_union_of_disjoint sep, ← pair]
  exact (two_mul _).symm

end BanditRL.OnlineBinomial
