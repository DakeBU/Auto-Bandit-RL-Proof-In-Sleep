import BanditRLProof.OnlineFairBank

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 53–55.
Turn causal fractions into signed amounts. The exact product handles every legal factor, including zero.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineLower

def fractionStakes (β : Bettor) : Bettor :=
  fun ε t u => β ε t u * (ε * ∏ i : Fin t,
    (1 + u i * β ε i.val (fun j => u ⟨j.val,lt_trans j.isLt i.isLt⟩)))

theorem fraction_stakes_at (β : Bettor) (ε : ℝ) (he : 0 < ε) (c : ℕ → ℝ) (t : ℕ) :
    stake (fractionStakes β) ε c t =
      β ε t (fun j => c j.val) * (ε * ∏ i ∈ range t, (1 + c i * β ε i (fun j => c j.val))) := by
  rw [stake, if_neg he.ne', fractionStakes, ← Fin.prod_univ_eq_prod_range]

theorem fraction_bank_product (β : Bettor) (ε : ℝ) (he : 0 < ε) (c : ℕ → ℝ) (T : ℕ) :
    betBank (fractionStakes β) ε c T =
      ε * ∏ t ∈ range T, (1 + c t * β ε t (fun j => c j.val)) := by
  induction T with
  | zero => simp [betBank]
  | succ t ih =>
    have step : betBank (fractionStakes β) ε c (t+1) =
        betBank (fractionStakes β) ε c t + c t * stake (fractionStakes β) ε c t := by
      rw [betBank, sum_range_succ, betBank, add_assoc]
    rw [step, ih, fraction_stakes_at β ε he, prod_range_succ]
    ring

theorem fraction_bank_safe (β : Bettor) (L ε : ℝ) (hL : 0 < L) (he : 0 < ε)
    (c : ℕ → ℝ) (T : ℕ) (hc : ∀ t < T, c t = -L ∨ c t = L)
    (hb : ∀ t < T, |β ε t (fun j => c j.val)| ≤ 1/L) :
    0 ≤ betBank (fractionStakes β) ε c T := by
  rw [fraction_bank_product β ε he]
  apply mul_nonneg he.le
  apply prod_nonneg
  intro i hi
  have t := mem_range.mp hi
  have small := (abs_le.mp (hb i t))
  have top := (le_div_iff₀ hL).mp small.2
  have bot := (le_div_iff₀ hL).mp (neg_le.mp small.1)
  rcases hc i t with e | e <;> rw [e] <;> nlinarith

end BanditRL.OnlineLower
