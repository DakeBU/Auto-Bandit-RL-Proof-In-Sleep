import BanditRLProof.RL.ChainRecursion
import BanditRLProof.RL.ForwardChain
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Use the weight from the scalar comparison and an order-dependent scale that covers the terminal derivative.
-/

open Finset Filter Topology
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainScale (H k m : ℕ) : ℝ :=
  (((H:ℝ)+1) / 3^(H+1)) * (4*((H:ℝ)+1)*(k:ℝ))^m

theorem chain_weight_neighbors (H j : ℕ) :
    chainWeight H (j+2) + chainWeight H j ≤ 4 * chainWeight H (j+1) := by
  unfold chainWeight
  rw [pow_succ,pow_succ]
  linarith [show (0:ℝ) < 3^j by positivity, show (0:ℝ) ≤ (H:ℝ) by positivity]

theorem chain_scale_nonneg (H k m : ℕ) :
    0 ≤ chainScale H k m := by
  unfold chainScale
  positivity

theorem chain_scale_step (H k m : ℕ) :
    (1-chainDiscount H) * chainScale H k (m+1) = 4 * (k:ℝ) * chainScale H k m := by
  unfold chainScale
  rw [pow_succ]
  linear_combination (4*(k:ℝ)*(((H:ℝ)+1)/3^(H+1))*(4*((H:ℝ)+1)*(k:ℝ))^m) *
    chain_discount_cost H

theorem chain_scale_terminal (H k m : ℕ) (hk : 1 ≤ k) :
    (H:ℝ)+1 ≤ chainScale H k m * chainWeight H (H+1) := by
  have hp : 1 ≤ 4*((H:ℝ)+1)*(k:ℝ) :=
    by
      have hk' : (1:ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [show (0:ℝ) ≤ H by positivity]
  have hv : 0 ≤ ((H:ℝ)+1) / 3^(H+1) := by positivity
  calc
    _ = (((H:ℝ)+1) / 3^(H+1)) * 3^(H+1) := by field_simp
    _ ≤ _ := mul_le_mul
      (le_mul_of_one_le_right hv (one_le_pow₀ hp)) (by unfold chainWeight; simp)
      (by positivity) (chain_scale_nonneg H k m)

end BanditRLProof.PolicyGradient
