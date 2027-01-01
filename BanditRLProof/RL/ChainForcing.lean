import BanditRLProof.RL.ChainScale

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Control the reflected boundary and the extra lower-order terms in the interior equation.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_scale_left (H k m : ℕ) :
    chainDiscount H * chainScale H k m * chainWeight H 1 ≤
      chainScale H k m * chainWeight H 0 := by
  have hu := mul_le_mul_of_nonneg_left (chain_weight_reflect H) (chain_scale_nonneg H k m)
  linarith only [hu]

theorem chain_scale_forcing (H k m j : ℕ) (hm : m+1 ≤ k)
    (a b : ℝ) (ha : a ≤ chainScale H k m * chainWeight H (j+2))
    (hb : b ≤ chainScale H k m * chainWeight H j) :
    chainDiscount H * (((m:ℝ)+1) * (a+b)) ≤
      (1-chainDiscount H) * chainScale H k (m+1) * chainWeight H (j+1) := by
  have hB := chain_scale_nonneg H k m
  have hw := chain_weight_positive H (j+1)
  have hab : a+b ≤ chainScale H k m * (4 * chainWeight H (j+1)) := by
    apply (add_le_add ha hb).trans
    rw [← mul_add]
    exact mul_le_mul_of_nonneg_left (chain_weight_neighbors H j) hB
  obtain ⟨hc,hd⟩ := chain_discount_range H
  have hk : (m:ℝ)+1 ≤ (k:ℝ) := by exact_mod_cast hm
  rw [chain_scale_step]
  calc
    _ ≤ chainDiscount H * (((m:ℝ)+1) * (chainScale H k m * (4 * chainWeight H (j+1)))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hab (by positivity)) hc
    _ ≤ ((m:ℝ)+1) * (chainScale H k m * (4 * chainWeight H (j+1))) :=
      mul_le_of_le_one_left (by positivity) hd.le
    _ ≤ (k:ℝ) * (chainScale H k m * (4 * chainWeight H (j+1))) :=
      mul_le_mul_of_nonneg_right hk (by positivity)
    _ = _ := by ring

end BanditRLProof.PolicyGradient
