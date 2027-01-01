import BanditRLProof.RL.DifferentiablePolicy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111-113.
Scalar derivative support for the fixed-state calculation on printed page 113. No interchange of differentiation with an infinite trajectory law is used.
-/

open Filter Topology Finset
open BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem log_derivative {A : Type*} [Fintype A] [Nonempty A]
    (z : ℝ → A → ℝ) (v : A → ℝ) (x : ℝ)
    (hz : ∀ b, HasDerivAt (fun u => z u b) (v b) x) (a : A) :
    HasDerivAt (fun u => Real.log (softmaxProbability (z u) a))
      (v a - ∑ b, softmaxProbability (z x) b * v b) x := by
  have hd : HasDerivAt (fun u => softmaxDenominator (z u))
      (∑ b, Real.exp (z x b) * v b) x :=
    HasDerivAt.fun_sum (A := fun b u => Real.exp (z u b))
      (A' := fun b => Real.exp (z x b) * v b) (fun b _ => (hz b).exp)
  have he : (fun u => Real.log (softmaxProbability (z u) a)) =
      fun u => z u a - Real.log (softmaxDenominator (z u)) := by
    funext u
    rw [softmaxProbability, Real.log_div (Real.exp_pos _).ne'
      (softmaxDenominator_pos _).ne', Real.log_exp]
  have hw : (∑ b, softmaxProbability (z x) b * v b) =
      (∑ b, Real.exp (z x b) * v b) / softmaxDenominator (z x) := by
    rw [sum_div]
    exact sum_congr rfl fun b _ => by rw [softmaxProbability, div_mul_eq_mul_div]
  rw [he, hw]
  exact (hz a).sub (hd.log (softmaxDenominator_pos _).ne')

theorem centered_derivative {A : Type*} [Fintype A] [Nonempty A]
    (z : ℝ → A → ℝ) (x : ℝ) (hz : ∀ b, DifferentiableAt ℝ (fun u => z u b) x) :
    (∑ a, softmaxProbability (z x) a *
      deriv (fun u => Real.log (softmaxProbability (z u) a)) x) = 0 := by
  let v : A → ℝ := fun b => deriv (fun u => z u b) x
  have he (a : A) := (log_derivative z v x (fun b => (hz b).hasDerivAt) a).deriv
  simp only [he, mul_sub, sum_sub_distrib, ← sum_mul, softmaxProbability_sum, one_mul, sub_self]

end BanditRLProof.PolicyGradient
