import BanditRLProof.RL.AscentDenominator
import Tests.AscentRow
import Tests.AscentReciprocal
import Mathlib.Tactic

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace Tests.AscentDenominatorCanary

open BanditRLProof.PolicyGradient Tests.AscentRowCanary Tests.AscentReciprocalCanary

theorem constant_rows (z : Bool → ℝ) :
    ∃ B : ℝ, 0 < B ∧ ∀ t : ℕ, t ≥ 7 → softmaxDenominator z ≤ B := by
  exact bounded_row_denominators (fun _ => z) 7 (by intros; rfl)
    (fun a => ⟨Real.exp (-z a),fun _ _ => le_rfl⟩)

theorem zero_denominator (t : ℕ) (ht : t ≥ 3) (g : ℕ → ℝ)
    (hg : ∀ n ≥ 3, g (n+1) ≤ g n) : g t ≤ g 3 := by
  have h := row_barrier_bound (fun _ => 0) g (fun _ => 0) 3 3 6 (by norm_num) (by norm_num)
    (by intros; norm_num) (by intros; norm_num)
    (by intro n hn; rw [div_zero]; exact sub_nonpos.mpr (hg n hn)) t ht
  simpa only [mul_zero, add_zero] using h

theorem signed_denominator (t : ℕ) (g : ℕ → ℝ) (hg : ∀ n, g (n+1) ≤ g n - 1) :
    g t ≤ g 0 := by
  have h := row_barrier_bound (fun _ => 0) g (fun _ => -1) 0 2 1 (by norm_num) (by norm_num)
    (by intros; norm_num) (by intros; norm_num)
    (by intro n _; norm_num; linarith [hg n]) t (Nat.zero_le _)
  simpa only [mul_zero, add_zero] using h

theorem loss_transfer (t : ℕ) (ht : 1 ≤ t) (f g D : ℕ → ℝ) (hf : ∀ n ≥ 1, 0 ≤ f n)
    (h : ∀ n ≥ 1, 2 / D n ≤ f n - f (n+1)) (hh : ∀ n ≥ 1, g (n+1) - g n ≤ 4 / D n) :
    g t ≤ g 1 + 2 * f 1 := by
  have hq := row_barrier_bound f g D 1 2 4 (by norm_num) (by norm_num) hf h hh t ht
  norm_num at hq
  exact hq

end Tests.AscentDenominatorCanary
