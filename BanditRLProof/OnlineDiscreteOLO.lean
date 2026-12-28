import BanditRLProof.OnlineTapePrice

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, p. 57.
Choose the comparator using the sum of the binary outcomes and translate the gain bound into regret.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineOrigin
open BanditRL.OnlineKT BanditRL.OnlineExperts
noncomputable section
namespace BanditRL.OnlineLower

def tapeComparator (U : ℝ) (c : ℕ → ℝ) (T : ℕ) : ℝ :=
  if 0 ≤ ktPrefix c T then U else -U

theorem tape_comparator (U : ℝ) (hU : 0 ≤ U) (c : ℕ → ℝ) (T : ℕ) :
    |tapeComparator U c T| = U ∧ tapeComparator U c T * ktPrefix c T = U * |ktPrefix c T| := by
  unfold tapeComparator
  split
  · rename_i hs
    rw [abs_of_nonneg hs,abs_of_nonneg hU]
    exact ⟨rfl,rfl⟩
  · rename_i hs
    rw [abs_neg,abs_of_nonneg hU,abs_of_neg (lt_of_not_ge hs)]
    exact ⟨rfl,by ring⟩

theorem reverse_regret (A : LinearPolicy (E := ℝ)) (U : ℝ) (hU : 0 ≤ U) (c : ℕ → ℝ) (T : ℕ) :
    linearCost A (-c) (tapeComparator U c T) T =
      U * |ktPrefix c T| - ∑ t ∈ range T, c t * linearRun A (-c) t := by
  rw [tape_gain,signed_regret,← (tape_comparator U hU c T).2]
  simp only [Pi.neg_apply,sum_neg_distrib,ktPrefix,
    show ∀ a b : ℝ, inner ℝ a b = b * a from fun _ _ => rfl]
  ring

theorem discrete_olo_witness (A : LinearPolicy (E := ℝ)) (T q : ℕ) (ht : 1 ≤ T) (hev : Even T) (hq : 0 < q) (h : 2*q ≤ T)
    (L ε : ℝ) (hL : 0 < L) (he : 0 < ε)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost A g 0 T ≤ ε) (U : ℝ) (hU : 0 ≤ U) :
    ∃ g : ℕ → ℝ, (∀ t < T, |g t| = L) ∧ ∃ u : ℝ, |u| = U ∧
      2*U*q*L - 3*ε/2 * (2*(q:ℝ)/Real.sqrt T+1) * Real.exp (2*(q:ℝ)^2/T + 31/10*(q:ℝ)^4/(T:ℝ)^3) + ε ≤
        ∑ t ∈ range T, g t * (linearRun A g t - u) := by
  obtain ⟨c,hc,hs,hg⟩ := priced_tape A T q ht hev hq h L ε hL he safe
  refine ⟨-c,fun t ht' => ?_,tapeComparator U c T,(tape_comparator U hU c T).1,?_⟩
  · exact (Real.norm_eq_abs _).symm.trans (reverse_legal T L hL.le c hc t ht')
  · rw [← real_regret_sum,reverse_regret A U hU c T]
    linarith only [hg,mul_le_mul_of_nonneg_left hs hU]

end BanditRL.OnlineLower
