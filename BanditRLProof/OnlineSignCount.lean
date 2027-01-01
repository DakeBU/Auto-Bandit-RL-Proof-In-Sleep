import BanditRLProof.OnlineBinomialTail
import BanditRLProof.OnlineFairSign
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5 and Appendix A.17, pp. 54–55.
Count positive positions on a Boolean tape and express the one-sided signed threshold as an inclusive binomial event.
-/

open Finset MeasureTheory ProbabilityTheory BanditRLProof.KLUCB BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineBinomial

def plusSet {n : ℕ} (w : Fin n → Bool) : Finset (Fin n) :=
  univ.filter fun i => w i = true

def upperSigns (m q : ℕ) : Finset (Fin (2*m) → Bool) :=
  univ.filter fun w => 2*(q:ℝ) ≤ ∑ i, signedOutcome (w i)

theorem plus_set_count (n k : ℕ) :
    ((univ : Finset (Fin n → Bool)).filter fun w => (plusSet w).card = k).card = n.choose k := by
  let bits := fun (s : Finset (Fin n)) (i : Fin n) => decide (i ∈ s)
  have restore (s : Finset (Fin n)) : plusSet (bits s) = s := by
    ext i
    simp [plusSet,bits]
  have total : (univ.powersetCard k : Finset (Finset (Fin n))).card = n.choose k := by
    rw [card_powersetCard, card_univ, Fintype.card_fin]
  rw [← total]
  refine card_bij' (fun w _ => plusSet w) (fun s _ => bits s) ?_ ?_ ?_ ?_
  · intro w hw
    exact mem_powersetCard_univ.mpr (mem_filter.mp hw).2
  · intro s hs
    exact mem_filter.mpr ⟨mem_univ _, by rw [restore]; exact mem_powersetCard_univ.mp hs⟩
  · intro w _
    funext i
    simp [bits, plusSet]
  · intro s _
    exact restore s

theorem sum_from_plus_set {n : ℕ} (w : Fin n → Bool) :
    ∑ i, signedOutcome (w i) = 2*((plusSet w).card:ℝ) - n := by
  calc
    _ = ∑ i, (2*(if w i = true then (1:ℝ) else 0) - 1) := by
      refine sum_congr rfl ?_
      intro i _
      cases h : w i <;> norm_num [signedOutcome]
    _ = _ := by
      rw [sum_sub_distrib, ← mul_sum, sum_boole]
      simp [plusSet]

theorem upper_signs_iff (m q : ℕ) (w : Fin (2*m) → Bool) :
    w ∈ upperSigns m q ↔ m+q ≤ (plusSet w).card := by
  rw [upperSigns, mem_filter, sum_from_plus_set, and_iff_right (mem_univ _)]
  push_cast
  rw [← Nat.cast_le (α := ℝ), Nat.cast_add]
  constructor <;> intro h <;> linarith

end BanditRL.OnlineBinomial
