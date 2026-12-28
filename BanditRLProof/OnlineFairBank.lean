import BanditRLProof.OnlineScaledCoin

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 53–55.
Cancel each predictable payment over the fair cube and recover the exact budget for the actual wealth function.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineLower

theorem fair_stake_total (n t : ℕ) (ht : t < n) (L ε : ℝ) (B : Bettor) :
    (∑ w : Fin n → Bool, coinTape L w t * stake B ε (coinTape L w) t) = 0 := by
  cases n with
  | zero => omega
  | succ n =>
    let i : Fin (n+1) := ⟨t,ht⟩
    let f := fun w : Fin (n+1) → Bool => L * stake B ε (coinTape L w) t
    have h := cube_prefix_cancels n i f (fun w v hp =>
      congrArg (L * ·) (stake_before_coin L ε B i w v hp))
    unfold cubeMean at h
    have s := (div_eq_zero_iff.mp h).resolve_right (by positivity)
    refine Eq.trans (sum_congr rfl ?_) s
    intro w _
    dsimp only [f,i]
    rw [coinTape, dif_pos ht]
    ring

theorem fair_bank_total (n : ℕ) (L ε : ℝ) (B : Bettor) :
    (∑ w : Fin n → Bool, betBank B ε (coinTape L w) n) = (2:ℝ)^n * ε := by
  unfold betBank
  rw [sum_add_distrib, sum_comm (s := univ) (t := range n)]
  have zero : (∑ t ∈ range n, ∑ w : Fin n → Bool,
      coinTape L w t * stake B ε (coinTape L w) t) = 0 :=
    sum_eq_zero fun t ht => fair_stake_total n t (mem_range.mp ht) L ε B
  rw [zero, add_zero, sum_const, nsmul_eq_mul, card_univ]
  simp

end BanditRL.OnlineLower
