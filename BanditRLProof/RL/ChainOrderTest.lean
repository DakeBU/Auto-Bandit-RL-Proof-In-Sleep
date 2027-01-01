import BanditRLProof.RL.ChainLogBudget

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Check eligibility using a product inequality, and control the logarithm of the positive power bound.
-/

open Real
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_order_size (H : ℕ) (h : 1 ≤ H) (k : ℕ)
    (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    k ≤ H := by
  have hx : (2:ℝ) ≤ 2*(H:ℝ) := by
    have ht : (1:ℝ) ≤ H := by exact_mod_cast h
    linarith
  have hl := chain_log_half _ hx
  have he := chain_order_product H h k hk
  have hs : (k:ℝ) ≤ H := by nlinarith [show (0:ℝ) ≤ k by positivity]
  exact_mod_cast hs

theorem chain_order_cost (H : ℕ) (h : 1 ≤ H) (k : ℕ)
    (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    (((3*k+2:ℕ):ℝ) * Real.log (2*(H:ℝ))) ≤ (3*(H:ℝ)/4) * Real.log 3 := by
  have hx : (2:ℝ) ≤ 2*(H:ℝ) := by
    have ht : (1:ℝ) ≤ H := by exact_mod_cast h
    linarith
  have hl := chain_log_half _ hx
  have he := chain_order_product H h k hk
  have hr := chain_log_half 3 (by norm_num)
  push_cast
  nlinarith [show (0:ℝ) ≤ H by positivity]

theorem chain_threshold_log_test (H : ℕ) (h : 1 ≤ H) (k : ℕ) :
    ((k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) ↔
      ((k:ℝ)+1) * (40 * Real.log (2*(H:ℝ))) ≤ (H:ℝ) := by
  refine ⟨chain_order_product H h k,fun he => ?_⟩
  have hx : (2:ℝ) ≤ 2*(H:ℝ) := by
    have ht : (1:ℝ) ≤ H := by exact_mod_cast h
    linarith
  have hl := chain_log_half _ hx
  exact le_sub_iff_add_le.mpr ((le_div_iff₀ (by linarith)).mpr he)

end BanditRLProof.PolicyGradient
