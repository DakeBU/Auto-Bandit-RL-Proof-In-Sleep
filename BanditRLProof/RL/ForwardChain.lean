import BanditRLProof.RL.ChainProfile

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Compute the always-forward return and compare it with the initial entry under the biased recurrence.
-/

open Finset
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_forward_return (H : ℕ) (D : ℕ → ℝ)
    (hd : ∀ i ≤ H, D i = chainDiscount H * D (i+1))
    (ht : D (H+1) = (H:ℝ)+1) :
    D 0 = chainDiscount H ^ (H+1) * ((H:ℝ)+1) := by
  have he (i : ℕ) (h : i ≤ H+1) : D 0 = chainDiscount H ^ i * D i := by
    induction i with
    | zero => simp
    | succ j ih =>
      rw [ih (by omega), hd j (by omega), pow_succ, mul_assoc]
  rw [he (H+1) le_rfl, ht]

theorem chain_discount_lower (H : ℕ) (h : 1 ≤ H) :
    (1:ℝ) / 8 ≤ chainDiscount H ^ (H+1) := by
  have h1 : (1:ℝ) ≤ H := by exact_mod_cast h
  have hh : (0:ℝ) < H := by linarith
  let u : ℝ := 1 + (H:ℝ)⁻¹
  have hu : 0 < u := by unfold u; positivity
  have hu2 : u ≤ 2 := by
    have e : (H:ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ h1
    unfold u
    linarith
  have hpow : u ^ H ≤ Real.exp 1 := by
    calc
      _ ≤ Real.exp ((H:ℝ)⁻¹) ^ H := pow_le_pow_left₀ hu.le
        (by unfold u; linarith [Real.add_one_le_exp ((H:ℝ)⁻¹)]) H
      _ = _ := by rw [← Real.exp_nat_mul, mul_inv_cancel₀ hh.ne']
  have h8 : u ^ (H+1) ≤ 8 := by
    rw [pow_succ]
    nlinarith [mul_le_mul hpow hu2 hu.le (Real.exp_pos _).le,Real.exp_one_lt_three]
  have he : chainDiscount H = u⁻¹ := by
    unfold chainDiscount u
    field_simp
  rw [he, inv_pow, one_div]
  exact inv_anti₀ (by positivity) h8

theorem chain_forward_lower (H : ℕ) (h : 1 ≤ H) (D : ℕ → ℝ)
    (hd : ∀ i ≤ H, D i = chainDiscount H * D (i+1))
    (ht : D (H+1) = (H:ℝ)+1) :
    ((H:ℝ)+1)/8 ≤ D 0 := by
  rw [chain_forward_return H D hd ht]
  have e := mul_le_mul_of_nonneg_right (chain_discount_lower H h)
    (show 0 ≤ (H:ℝ)+1 by positivity)
  linarith

theorem chain_recurrence_gap (H : ℕ) (h : 1 ≤ H) (p V D : ℕ → ℝ) (J : ℝ)
    (hp : ∀ j < H, p (j+1) ∈ Set.Icc (0:ℝ) (1/4))
    (hl : V 0 = chainDiscount H * V 1)
    (hi : ∀ j < H, V (j+1) = chainDiscount H * (p (j+1) * V (j+2) + (1-p (j+1)) * V j))
    (ht : V (H+1) ≤ (H:ℝ)+1)
    (hd : ∀ i ≤ H, D i = chainDiscount H * D (i+1))
    (he : D (H+1) = (H:ℝ)+1)
    (hj : D 0 ≤ J) :
    ((H:ℝ)+1)/8 - ((H:ℝ)+1)^2/3^H ≤ J - V 0 := by
  exact sub_le_sub ((chain_forward_lower H h D hd he).trans hj)
    (chain_value_upper H p V hp hl hi ht)

end BanditRLProof.PolicyGradient
