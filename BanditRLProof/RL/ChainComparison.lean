import BanditRLProof.RL.ChainDiscount

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Use a maximum excess over the profile to compare an inhomogeneous recurrence without assuming that the unknown is nonnegative.
-/

open Finset
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_weight_reflect (H : ℕ) :
    chainDiscount H * chainWeight H 1 ≤ chainWeight H 0 := by
  unfold chainWeight chainDiscount
  rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  norm_num
  nlinarith

theorem chain_weight_interior (H j : ℕ) (p : ℝ) (hp : p ≤ 1/4) :
    p * chainWeight H (j+2) + (1-p) * chainWeight H j ≤ chainWeight H (j+1) := by
  unfold chainWeight
  rw [pow_succ, pow_succ]
  nlinarith [mul_le_mul_of_nonneg_right hp (by positivity : (0:ℝ) ≤ 3^j)]

theorem chain_comparison (H : ℕ) (p X : ℕ → ℝ) (B : ℝ) (hb : 0 ≤ B)
    (hp : ∀ j < H, p (j+1) ∈ Set.Icc (0:ℝ) (1/4))
    (hl : X 0 ≤ B * chainWeight H 0 - chainDiscount H * B * chainWeight H 1 +
      chainDiscount H * X 1)
    (hi : ∀ j < H, X (j+1) ≤ (1-chainDiscount H) * B * chainWeight H (j+1) +
      chainDiscount H * (p (j+1) * X (j+2) + (1-p (j+1)) * X j))
    (ht : X (H+1) ≤ B * chainWeight H (H+1)) :
    ∀ i ≤ H+1, X i ≤ B * chainWeight H i := by
  let Y := fun i => X i - B * chainWeight H i
  let g := chainDiscount H
  obtain ⟨hg,hg1⟩ := chain_discount_range H
  obtain ⟨m,hm,hmax⟩ := (range (H+2)).exists_max_image Y (by simp)
  have hm' := mem_range.mp hm
  have hall (i : ℕ) (h : i ≤ H+1) : X i ≤ B * chainWeight H i + Y m := by
    have ha := hmax i (mem_range.mpr (by omega))
    exact sub_le_iff_le_add'.mp ha
  suffices Y m ≤ 0 by
    intro i h
    exact (hall i h).trans (by linarith)
  by_contra! hpos
  have hs : g * Y m < Y m := mul_lt_of_lt_one_left hpos hg1
  by_cases hend : m = H+1
  · subst m
    exact (not_lt_of_ge ht) (sub_pos.mp hpos)
  suffices Y m ≤ g * Y m from hs.not_ge this
  cases m with
  | zero =>
    have hnext := mul_le_mul_of_nonneg_left (hall 1 (by omega)) hg
    change X 0 - B * chainWeight H 0 ≤ chainDiscount H * Y 0
    linarith
  | succ j =>
    have hj : j < H := by omega
    obtain ⟨hp0,hp1⟩ := hp j hj
    have hrow : p (j+1) * X (j+2) + (1-p (j+1)) * X j ≤
        B * chainWeight H (j+1) + Y (j+1) := by
      calc
        _ ≤ p (j+1) * (B * chainWeight H (j+2) + Y (j+1)) +
            (1-p (j+1)) * (B * chainWeight H j + Y (j+1)) :=
          add_le_add (mul_le_mul_of_nonneg_left (hall _ (by omega)) hp0)
            (mul_le_mul_of_nonneg_left (hall _ (by omega)) (by linarith))
        _ = B * (p (j+1) * chainWeight H (j+2) + (1-p (j+1)) * chainWeight H j) +
            Y (j+1) := by ring
        _ ≤ _ := add_le_add_left (mul_le_mul_of_nonneg_left
          (chain_weight_interior H j _ hp1) hb) _
    change X (j+1) - B * chainWeight H (j+1) ≤ chainDiscount H * Y (j+1)
    linarith only [hi j hj, mul_le_mul_of_nonneg_left hrow hg]

end BanditRLProof.PolicyGradient
