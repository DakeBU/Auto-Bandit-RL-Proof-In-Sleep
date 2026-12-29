import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
Agarwal et al., June 27, 2026. Lemma A.6 on p. 190. Retain the ratio one third in the
quadratic majorant for the scalar exponential.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem third_factorial (n : ℕ) : 2*(3:ℝ)^n ≤ (Nat.factorial (n+2):ℝ) := by
  induction n with
  | zero => norm_num [Nat.factorial]
  | succ n ih =>
    rw [show n.succ+2=n+2+1 from rfl,Nat.factorial_succ,pow_succ,← mul_assoc,mul_comm _ 3]
    push_cast
    exact mul_le_mul (by linarith [Nat.cast_nonneg (α := ℝ) n]) ih
      (by positivity) (by positivity)

theorem third_remainder :
  ∀ x r : ℝ, |x| ≤ r → r < 3 →
    Real.exp x ≤ 1 + x + x^2 / (2*(1-r/3)) := by
  intro x r hx hr
  have hr0 := (abs_nonneg x).trans hx
  have hs := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hs
  have ht := hs.summable
  have h1 := (summable_nat_add_iff 2).mpr ht
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ r/3) (by linarith : r/3 < 1)
  have h2 := hg.mul_left (x^2/2)
  have h (n : ℕ) :
      x^(n+2)/(Nat.factorial (n+2):ℝ) ≤ x^2/2*(r/3)^n := by
    have hp := pow_le_pow_left₀ (abs_nonneg x) hx n
    have hv := (le_abs_self (x^n)).trans (by rw [abs_pow]; exact hp : |x^n| ≤ r^n)
    calc
      _ ≤ r^n*x^2/(Nat.factorial (n+2):ℝ) := by
        rw [pow_add]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) (by positivity)
      _ ≤ r^n*x^2/(2*3^n) := div_le_div_of_nonneg_left (by positivity) (by positivity)
        (third_factorial n)
      _ = _ := by rw [div_pow];ring
  have he := h1.tsum_le_tsum h h2.summable
  rw [h2.tsum_eq,← div_eq_mul_inv,div_div] at he
  rw [← hs.tsum_eq,← ht.sum_add_tsum_nat_add 2]
  simpa [Finset.sum_range_succ] using add_le_add_right he (1+x)

end BanditRLProof.RL.ScalarConcentration
