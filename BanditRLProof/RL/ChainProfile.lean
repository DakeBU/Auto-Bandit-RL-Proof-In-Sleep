import BanditRLProof.RL.ChainComparison

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Bound the entire discounted profile and then the entry at the initial state.
-/

open Finset
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_value_profile (H : ℕ) (p V : ℕ → ℝ)
    (hp : ∀ j < H, p (j+1) ∈ Set.Icc (0:ℝ) (1/4))
    (hl : V 0 = chainDiscount H * V 1)
    (hi : ∀ j < H, V (j+1) = chainDiscount H * (p (j+1) * V (j+2) + (1-p (j+1)) * V j))
    (ht : V (H+1) ≤ (H:ℝ)+1) :
    ∀ i ≤ H+1, V i ≤ (((H:ℝ)+1) / 3^(H+1)) * chainWeight H i := by
  let B := ((H:ℝ)+1) / 3^(H+1)
  have hb : 0 ≤ B := by unfold B; positivity
  apply chain_comparison H p V B hb hp
  · have h := mul_le_mul_of_nonneg_left (chain_weight_reflect H) hb
    linarith
  · intro j hj
    rw [hi j hj]
    exact le_add_of_nonneg_left (mul_nonneg
      (mul_nonneg (sub_nonneg.mpr (chain_discount_range H).2.le) hb) (chain_weight_positive _ _).le)
  · apply ht.trans
    calc
      _ = B * 3^(H+1) := by unfold B; field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_left (by unfold chainWeight; simp) hb

theorem chain_value_upper (H : ℕ) (p V : ℕ → ℝ)
    (hp : ∀ j < H, p (j+1) ∈ Set.Icc (0:ℝ) (1/4))
    (hl : V 0 = chainDiscount H * V 1)
    (hi : ∀ j < H, V (j+1) = chainDiscount H * (p (j+1) * V (j+2) + (1-p (j+1)) * V j))
    (ht : V (H+1) ≤ (H:ℝ)+1) :
    V 0 ≤ ((H:ℝ)+1)^2 / 3^H := by
  apply (chain_value_profile H p V hp hl hi ht 0 (by omega)).trans
  unfold chainWeight
  rw [pow_succ, pow_zero]
  field_simp
  nlinarith

end BanditRLProof.PolicyGradient
