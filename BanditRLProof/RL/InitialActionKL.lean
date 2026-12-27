import BanditRLProof.RL.ActionKL

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 126–128.
Prove nonnegativity and the initial log-cardinality cap even when a comparator drops actions.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem actionKL_nonneg {A : Type*} [Fintype A] [Nonempty A]
    (u z : A → ℝ) (hu : ∀ a, 0 ≤ u a) (hs : ∑ a, u a = 1) :
    0 ≤ actionKL u z := by
  have h (a : A) : u a - softmaxProbability z a ≤
      u a * Real.log (u a / softmaxProbability z a) := by
    have hp := softmaxProbability_pos z a
    rcases (hu a).eq_or_lt with ha | ha
    · rw [← ha, zero_mul]
      exact sub_nonpos.mpr hp.le
    have hm := Real.log_le_sub_one_of_pos (div_pos hp ha)
    rw [Real.log_div hp.ne' ha.ne'] at hm
    rw [Real.log_div ha.ne' hp.ne']
    have e := mul_le_mul_of_nonneg_left hm ha.le
    rw [mul_sub (u a) (_ / _) 1, mul_div_cancel₀ _ ha.ne'] at e
    linarith
  have hsum := sum_le_sum (s := univ) (fun i _ => h i)
  rw [sum_sub_distrib, hs, softmaxProbability_sum, sub_self] at hsum
  exact hsum

theorem actionKL_initial_identity {A : Type*} [Fintype A] [Nonempty A]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (hs : ∑ a, u a = 1) :
    actionKL u 0 = Real.log (Fintype.card A : ℝ) + ∑ a, u a * Real.log (u a) := by
  have hn : 0 < (Fintype.card A : ℝ) := by positivity
  have h (a : A) : u a * Real.log (u a / softmaxProbability (0 : A → ℝ) a) =
      u a * Real.log (Fintype.card A : ℝ) + u a * Real.log (u a) := by
    rcases (hu a).eq_or_lt with ha | ha
    · simp [← ha]
    have hp : softmaxProbability (0 : A → ℝ) a = 1 / (Fintype.card A : ℝ) := by
      simp [softmaxProbability, softmaxDenominator]
    rw [hp, one_div, div_inv_eq_mul, Real.log_mul ha.ne' hn.ne']
    ring
  simp only [actionKL, h, sum_add_distrib, ← Finset.sum_mul, hs, one_mul]

theorem actionKL_initial_bound {A : Type*} [Fintype A] [Nonempty A]
    (u : A → ℝ) (hu : ∀ a, 0 ≤ u a) (hs : ∑ a, u a = 1) :
    actionKL u 0 ≤ Real.log (Fintype.card A : ℝ) := by
  rw [actionKL_initial_identity u hu hs]
  apply add_le_of_nonpos_right
  apply sum_nonpos
  intro i _
  have hl : u i ≤ 1 := by
    rw [← hs]
    exact single_le_sum (fun a _ => hu a) (mem_univ i)
  exact mul_nonpos_of_nonneg_of_nonpos (hu i) (Real.log_nonpos (hu i) hl)

end BanditRLProof.PolicyGradient
