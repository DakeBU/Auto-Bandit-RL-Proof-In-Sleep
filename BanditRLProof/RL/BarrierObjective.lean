import BanditRLProof.RL.UniformRowKL

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–124.
Equation (10.4). Retain the additive constant and the uniform state law. With a nonnegative coefficient the regularized objective lies below the original and agrees at zero logits.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def barrierObjective {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (J : (S → A → ℝ) → ℝ) (κ : ℝ) (θ : S → A → ℝ) : ℝ :=
  J θ + κ / ((Fintype.card S : ℝ) * (Fintype.card A : ℝ)) *
    (∑ u, ∑ b, Real.log (softmaxProbability (θ u) b)) + κ * Real.log (Fintype.card A : ℝ)

theorem barrier_average {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (J : (S → A → ℝ) → ℝ) (κ : ℝ) (θ : S → A → ℝ) :
    barrierObjective J κ θ = J θ - κ * ((1 / (Fintype.card S : ℝ)) * ∑ u, uniformRowKL (θ u)) := by
  have ha : 0 < (Fintype.card A : ℝ) := by positivity
  have hs : 0 < (Fintype.card S : ℝ) := by positivity
  simp only [barrierObjective,uniform_row_expand,Finset.sum_sub_distrib,Finset.sum_const,
    card_univ,nsmul_eq_mul,← Finset.mul_sum]
  field_simp
  ring

theorem barrier_bounds {S A : Type*} [Fintype S] [Fintype A] [Nonempty S] [Nonempty A]
    (J : (S → A → ℝ) → ℝ) (κ : ℝ) (hk : 0 ≤ κ) (θ : S → A → ℝ) :
    barrierObjective J κ θ ≤ J θ ∧ barrierObjective J κ 0 = J 0 := by
  rw [barrier_average,barrier_average]
  constructor
  · exact sub_le_self _ (mul_nonneg hk (mul_nonneg (by positivity)
      (Finset.sum_nonneg fun _ _ => uniform_row_nonneg _)))
  · simp [uniform_row_zero]

end BanditRLProof.PolicyGradient
