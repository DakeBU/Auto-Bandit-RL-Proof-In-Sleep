import BanditRLProof.RL.ChainOrderTest

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Separate the natural exponent on the growth factor from the real exponent on the decay rate.
-/

open Real
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_cost_power (H : ℕ) (h : 1 ≤ H) (k : ℕ) (hk : k ≤ H) :
    (((H:ℝ)+1)^2 / 3^H) * (4*((H:ℝ)+1)*(k:ℝ))^k ≤
      (2*(H:ℝ))^(3*k+2) / 3^H := by
  have hx : (1:ℝ) ≤ H := by exact_mod_cast h
  have ht : (k:ℝ) ≤ H := by exact_mod_cast hk
  have hf : 4*((H:ℝ)+1)*(k:ℝ) ≤ (2*(H:ℝ))^3 := by
    calc
      _ ≤ 4*(2*(H:ℝ))*(H:ℝ) := by gcongr; linarith
      _ ≤ _ := by nlinarith [mul_nonneg (sq_nonneg (H:ℝ)) (sub_nonneg.mpr hx)]
  rw [div_mul_eq_mul_div,pow_add,pow_mul,mul_comm (((H:ℝ)+1)^2)]
  gcongr
  linarith

theorem chain_cost_exponential (H : ℕ) (h : 1 ≤ H) (k : ℕ)
    (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    (2*(H:ℝ))^(3*k+2) / 3^H ≤ (1/3:ℝ)^((H:ℝ)/4) := by
  have hp : 0 < (H:ℝ) := by exact_mod_cast h
  have he := chain_order_cost H h k hk
  rw [← Real.log_le_log_iff (by positivity) (by positivity)]
  rw [Real.log_div (by positivity) (by positivity),Real.log_pow,Real.log_pow,
    Real.log_rpow (by norm_num),one_div,Real.log_inv]
  linarith only [he]

theorem chain_threshold_decay (H : ℕ) (h : 1 ≤ H) (k : ℕ)
    (hk : (k:ℝ) ≤ (H:ℝ) / (40 * Real.log (2*(H:ℝ))) - 1) :
    (((H:ℝ)+1)^2 / 3^H) * (4*((H:ℝ)+1)*(k:ℝ))^k ≤ (1/3:ℝ)^((H:ℝ)/4) := by
  exact (chain_cost_power H h k (chain_order_size H h k hk)).trans
    (chain_cost_exponential H h k hk)

end BanditRLProof.PolicyGradient
