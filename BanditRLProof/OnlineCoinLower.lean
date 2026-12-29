import BanditRLProof.OnlineFractionStakes

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 53–55.
Choose one tape satisfying the source imbalance and both wealth bounds. Include the fraction strategy as a direct instance.
-/

open Finset BanditRLProof.KLUCB BanditRL.OnlineBetting BanditRL.OnlineExperts BanditRL.OnlineKT
noncomputable section
namespace BanditRL.OnlineLower

theorem theorem_5_5 (T q : ℕ) (ht : 1 ≤ T) (hev : Even T) (hq : 0 < q) (h : 2*q ≤ T)
    (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) (B : Bettor)
    (safe : ∀ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) → 0 ≤ betBank B ε c T) :
    ∃ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) ∧ 2*(q:ℝ)*L ≤ |ktPrefix c T| ∧
      betBank B ε c T ≤ 3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) *
        Real.exp ((T:ℝ) * bernoulliKLCore (1/2+(q:ℝ)/T) (1/2)) ∧
      3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp ((T:ℝ) * bernoulliKLCore (1/2+(q:ℝ)/T) (1/2)) ≤
        3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp (2*(q:ℝ)^2/T + 31/10 * (q:ℝ)^4/(T:ℝ)^3) := by
  have ht' : 0 < (T:ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hq' : (q:ℝ) ≤ (T:ℝ)/2 := by
    have b : 2*(q:ℝ) ≤ (T:ℝ) := by exact_mod_cast h
    linarith
  have upper := BanditRL.OnlineBinomial.fair_kl_quartic_exp T q ht' (Nat.cast_nonneg q) hq'
  obtain ⟨m,rfl⟩ := even_iff_two_dvd.mp hev
  have hm : 1 ≤ m := by omega
  let F := fun w : Fin (2*m) → Bool => betBank B ε (coinTape L w) (2*m)
  obtain ⟨w,hw,low⟩ := BanditRL.OnlineBinomial.outer_signs_witness m q hm hq (by omega)
    ε he.le F (fun w => safe (coinTape L w) (coin_tape_support L w)) (fair_bank_total _ L ε B).le
  refine ⟨coinTape L w, coin_tape_support L w, ?_, ?_, ?_⟩
  · rw [coin_tape_sum, abs_mul, abs_of_pos hL, mul_comm L]
    exact mul_le_mul_of_nonneg_right hw hL.le
  · push_cast
    exact low
  · exact mul_le_mul_of_nonneg_left upper (by positivity)

theorem fraction_path_bound (T q : ℕ) (ht : 1 ≤ T) (hev : Even T) (hq : 0 < q) (h : 2*q ≤ T)
    (L ε : ℝ) (hL : 0 < L) (he : 0 < ε) (β : Bettor)
    (hb : ∀ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) → ∀ t < T, |β ε t (fun j => c j.val)| ≤ 1/L) :
    ∃ c : ℕ → ℝ, (∀ t < T, c t = -L ∨ c t = L) ∧ 2*(q:ℝ)*L ≤ |ktPrefix c T| ∧
      ε * (∏ t ∈ range T, (1 + c t * β ε t (fun j => c j.val))) ≤
        3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp ((T:ℝ) * bernoulliKLCore (1/2+(q:ℝ)/T) (1/2)) ∧
      3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp ((T:ℝ) * bernoulliKLCore (1/2+(q:ℝ)/T) (1/2)) ≤
        3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp (2*(q:ℝ)^2/T + 31/10 * (q:ℝ)^4/(T:ℝ)^3) := by
  have safe (c : ℕ → ℝ) (hc : ∀ t < T, c t = -L ∨ c t = L) :=
    fraction_bank_safe β L ε hL he c T hc (hb c hc)
  obtain ⟨c,hc,hi,hfirst,hsecond⟩ := theorem_5_5 T q ht hev hq h L ε hL he (fractionStakes β) safe
  rw [fraction_bank_product β ε he] at hfirst
  exact ⟨c,hc,hi,hfirst,hsecond⟩

end BanditRL.OnlineLower
