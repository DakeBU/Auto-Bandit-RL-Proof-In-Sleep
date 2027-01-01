import BanditRLProof.OnlineReversedBet

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 57.
Keep the same sequence when deriving the imbalance and the upper bound on betting gain.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineOrigin
open BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace BanditRL.OnlineLower

theorem reverse_capital (A : LinearPolicy (E := ℝ)) (c : ℕ → ℝ) (ε : ℝ) (t : ℕ) :
    ε - linearCost A (-c) 0 (t+1) =
      ε - linearCost A (-c) 0 t + c t * linearRun A (-c) t := by
  rw [real_regret_sum,real_regret_sum,sum_range_succ,Pi.neg_apply]
  ring

theorem reverse_product (A : LinearPolicy (E := ℝ)) (T : ℕ) (L ε : ℝ) (hL : 0 < L)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost A g 0 T ≤ ε)
    (c : ℕ → ℝ) (hc : ∀ i < T, c i = -L ∨ c i = L) (n : ℕ) (hn : n ≤ T) :
    ε - linearCost A (-c) 0 n =
      ε * ∏ t ∈ range n, (1 + c t * reversedFraction A ε t (fun j => c j.val)) := by
  induction n with
  | zero => simp [real_regret_sum]
  | succ n ih =>
    have ht : n < T := hn
    rw [reverse_capital,prod_range_succ,← mul_assoc,← ih ht.le,
      (reverse_fraction A T L ε hL safe c hc n ht).1]
    ring

theorem tape_gain (A : LinearPolicy (E := ℝ)) (c : ℕ → ℝ) (n : ℕ) :
    ∑ t ∈ range n, c t * linearRun A (-c) t = -linearCost A (-c) 0 n := by
  simp [real_regret_sum]

theorem priced_tape (A : LinearPolicy (E := ℝ)) (T q : ℕ) (ht : 1 ≤ T) (hev : Even T) (hq : 0 < q) (h : 2*q ≤ T)
    (L ε : ℝ) (hL : 0 < L) (he : 0 < ε)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost A g 0 T ≤ ε) :
    ∃ c : ℕ → ℝ, (∀ i < T, c i = -L ∨ c i = L) ∧ 2*(q:ℝ)*L ≤ |ktPrefix c T| ∧
      (∑ t ∈ range T, c t * linearRun A (-c) t) ≤
        3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp (2*(q:ℝ)^2/T + 31/10*(q:ℝ)^4/(T:ℝ)^3) - ε := by
  obtain ⟨c,hc,hs,hb,hp⟩ := fraction_path_bound T q ht hev hq h L ε hL he
    (reversedFraction A) (fun c hc t ht' => (reverse_fraction A T L ε hL safe c hc t ht').2)
  refine ⟨c,hc,hs,?_⟩
  rw [← reverse_product A T L ε hL safe c hc T le_rfl] at hb
  rw [tape_gain]
  linarith only [hb.trans hp]

end BanditRL.OnlineLower
