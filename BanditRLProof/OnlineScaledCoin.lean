import BanditRLProof.OnlineBettingReduction
import BanditRLProof.OnlineSignTape
import BanditRLProof.OnlineFairQuartic
import BanditRLProof.OnlineTailWitness
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 53–55.
Encode a legal tape at the source scale and identify the strict history available to a stake.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineLower

def coinTape {n : ℕ} (L : ℝ) (w : Fin n → Bool) (t : ℕ) : ℝ :=
  if h : t < n then L * signedOutcome (w ⟨t,h⟩) else 0

theorem coin_tape_support {n : ℕ} (L : ℝ) (w : Fin n → Bool) (t : ℕ) (ht : t < n) :
    coinTape L w t = -L ∨ coinTape L w t = L := by
  rw [coinTape, dif_pos ht]
  cases h : w ⟨t,ht⟩ <;> simp [signedOutcome]

theorem coin_tape_sum {n : ℕ} (L : ℝ) (w : Fin n → Bool) :
    ktPrefix (coinTape L w) n = L * ∑ i, signedOutcome (w i) := by
  rw [ktPrefix, ← Fin.sum_univ_eq_sum_range, mul_sum]
  refine sum_congr rfl ?_
  intro i _
  rw [coinTape, dif_pos i.isLt]

theorem stake_before_coin {n : ℕ} (L ε : ℝ) (B : Bettor) (i : Fin n) (w v : Fin n → Bool)
    (hp : ∀ j < i, w j = v j) :
    stake B ε (coinTape L w) i.val = stake B ε (coinTape L v) i.val := by
  have history : (fun j : Fin i.val => coinTape L w j.val) =
      (fun j : Fin i.val => coinTape L v j.val) := by
    funext j
    have hj := lt_trans j.isLt i.isLt
    rw [coinTape, coinTape, dif_pos hj, dif_pos hj, hp ⟨j.val,hj⟩ j.isLt]
  unfold stake
  rw [history]

end BanditRL.OnlineLower
