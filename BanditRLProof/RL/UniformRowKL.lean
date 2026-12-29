import BanditRLProof.RL.GradientTrajectory
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–124.
For a finite softmax row, expand the divergence from the uniform action distribution and prove its nonnegativity and its value at zero logits.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def uniformRowKL {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) : ℝ :=
  ∑ a, (1 / (Fintype.card A : ℝ)) * Real.log ((1 / (Fintype.card A : ℝ)) / softmaxProbability z a)

theorem uniform_row_expand {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) :
    uniformRowKL z = -Real.log (Fintype.card A : ℝ) -
      (1 / (Fintype.card A : ℝ)) * ∑ b, Real.log (softmaxProbability z b) := by
  have hp : 0 < (Fintype.card A : ℝ) := by positivity
  unfold uniformRowKL
  rw [← Finset.mul_sum]
  have e (b : A) : Real.log ((1 / (Fintype.card A : ℝ)) / softmaxProbability z b) =
      -Real.log (Fintype.card A : ℝ) - Real.log (softmaxProbability z b) := by
    rw [Real.log_div (by positivity) (softmaxProbability_pos z b).ne',one_div,Real.log_inv]
  simp only [e,Finset.sum_sub_distrib,Finset.sum_const,card_univ,nsmul_eq_mul]
  field_simp

theorem uniform_row_nonneg {A : Type*} [Fintype A] [Nonempty A] (z : A → ℝ) :
    0 ≤ uniformRowKL z := by
  have hp : 0 < (Fintype.card A : ℝ) := by positivity
  let q := 1 / (Fintype.card A : ℝ)
  have hq : 0 < q := by unfold q; positivity
  have h (b : A) : q - softmaxProbability z b ≤
      q * Real.log (q / softmaxProbability z b) := by
    have hb := softmaxProbability_pos z b
    have e := Real.log_le_sub_one_of_pos (div_pos hb hq)
    rw [Real.log_div hb.ne' hq.ne'] at e
    rw [Real.log_div hq.ne' hb.ne']
    have u := mul_le_mul_of_nonneg_left e hq.le
    rw [mul_sub q (_ / _) 1, mul_div_cancel₀ _ hq.ne'] at u
    linarith
  have hsum := Finset.sum_le_sum (s := univ) (fun i _ => h i)
  have hq1 : (∑ _i : A, q) = 1 := by
    simp only [Finset.sum_const,card_univ,nsmul_eq_mul,q]
    field_simp
  rw [Finset.sum_sub_distrib,hq1,softmaxProbability_sum,sub_self] at hsum
  exact hsum

theorem uniform_row_zero {A : Type*} [Fintype A] [Nonempty A] :
    uniformRowKL (0 : A → ℝ) = 0 := by
  have hp : 0 < (Fintype.card A : ℝ) := by positivity
  unfold uniformRowKL
  apply Finset.sum_eq_zero
  intro a _
  have e : softmaxProbability (0 : A → ℝ) a = 1 / (Fintype.card A : ℝ) := by
    simp [softmaxProbability,softmaxDenominator]
  rw [e,div_self (by positivity),Real.log_one,mul_zero]

end BanditRLProof.PolicyGradient
