import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Bound the positive denominator and clear it in the derivative-order condition.
-/

open Real
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_log_half (x : ℝ) (h : 2 ≤ x) :
    1/2 ≤ Real.log x := by
  have ht : (0:ℝ) < x := by linarith
  have he := Real.log_le_sub_one_of_pos (show 0 < x⁻¹ by positivity)
  rw [Real.log_inv] at he
  have hu : x⁻¹ ≤ (2:ℝ)⁻¹ := by
    simpa only [one_div] using one_div_le_one_div_of_le (by norm_num) h
  linarith

theorem chain_order_product (H : ℕ) (h : 1 ≤ H) (k : ℕ)
    (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    ((k:ℝ)+1) * (40 * Real.log (2*(H:ℝ))) ≤ (H:ℝ) := by
  have hx : (2:ℝ) ≤ 2*(H:ℝ) := by
    have ht : (1:ℝ) ≤ H := by exact_mod_cast h
    linarith
  have hl := chain_log_half _ hx
  exact (le_div_iff₀ (show 0 < 40 * Real.log (2*(H:ℝ)) by linarith)).mp (by linarith)

end BanditRLProof.PolicyGradient
