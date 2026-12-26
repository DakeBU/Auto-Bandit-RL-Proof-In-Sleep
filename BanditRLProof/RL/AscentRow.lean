import BanditRLProof.RL.TabularSoftmax
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, p. 121.
Derived argument for (10.3). Preserve total logits and compare the new row average of the old advantage to zero.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def ascentRow {A : Type*} [Fintype A] (z b : A → ℝ) (c : ℝ) : A → ℝ :=
  fun i => z i + c * (softmaxProbability z i * b i)

theorem ascent_row_mass {A : Type*} [Fintype A] [Nonempty A] (z b : A → ℝ) (c : ℝ)
    (hcenter : ∑ a, softmaxProbability z a * b a = 0) :
    ∑ a, ascentRow z b c a = ∑ a, z a := by
  simp only [ascentRow, sum_add_distrib, ← mul_sum, hcenter, mul_zero, add_zero]

theorem ascent_row_gain {A : Type*} [Fintype A] [Nonempty A] (z b : A → ℝ) (c : ℝ) (hc : 0 ≤ c)
    (hcenter : ∑ a, softmaxProbability z a * b a = 0) :
    0 ≤ ∑ a, softmaxProbability (ascentRow z b c) a * b a := by
  have ident (y : A → ℝ) :
      (∑ a, softmaxProbability y a * b a) =
        (∑ a, Real.exp (y a) * b a) / softmaxDenominator y := by
    simp only [softmaxProbability, div_mul_eq_mul_div, sum_div]
  rw [ident, div_eq_zero_iff] at hcenter
  have h := hcenter.resolve_right (softmaxDenominator_pos z).ne'
  rw [ident]
  refine div_nonneg ?_ (softmaxDenominator_pos _).le
  rw [← h]
  apply sum_le_sum
  intro a _
  have hp := softmaxProbability_nonneg z a
  rcases le_total 0 (b a) with ha | ha
  · have ht : z a ≤ ascentRow z b c a := le_add_of_nonneg_right (by positivity)
    exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ht) ha
  · have ht : ascentRow z b c a ≤ z a :=
      add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hc (mul_nonpos_of_nonneg_of_nonpos hp ha))
    exact mul_le_mul_of_nonpos_right (Real.exp_le_exp.mpr ht) ha

end BanditRLProof.PolicyGradient
