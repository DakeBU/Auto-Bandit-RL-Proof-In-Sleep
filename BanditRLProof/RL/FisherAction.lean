import BanditRLProof.RL.VectorPolicy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–126.
Pair a log score with any direction and compute the action of the weighted outer-product average by centering each row.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def logitRowMean {S A : Type*} [Fintype S] [Fintype A]
    (θ : S → A → ℝ) (w : EuclideanSpace ℝ (S × A)) (s : S) : ℝ :=
  ∑ a, softmaxProbability (θ s) a * w (s,a)

def logitFisher {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (θ : S → A → ℝ) (d : S → ℝ) : EuclideanSpace ℝ (S × A) →ₗ[ℝ] EuclideanSpace ℝ (S × A) :=
  ∑ s, d s • ∑ a, softmaxProbability (θ s) a •
    (innerₗ _ (scoreVector vectorPolicy (tableVector θ) (s,a))).smulRight
      (scoreVector vectorPolicy (tableVector θ) (s,a))

theorem vector_score_inner {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (w : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    inner ℝ (scoreVector vectorPolicy (tableVector θ) (s,a)) w = w (s,a) - logitRowMean θ w s := by
  refine (EuclideanSpace.inner_eq_star_dotProduct _ _).trans ?_
  rw [star_trivial, dotProduct, Fintype.sum_prod_type]
  simp only [vector_score_coordinate, mul_ite, mul_zero, sum_ite_irrel, sum_const_zero]
  simp only [sum_ite_eq, mem_univ, if_true, mul_sub, sum_sub_distrib]
  simp [logitRowMean, mul_comm]

theorem logit_row_center {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    (θ : S → A → ℝ) (w : EuclideanSpace ℝ (S × A)) (s : S) :
    ∑ a, softmaxProbability (θ s) a * (w (s,a) - logitRowMean θ w s) = 0 := by
  simp only [mul_sub, sum_sub_distrib]
  rw [← sum_mul, softmaxProbability_sum, one_mul]
  exact sub_self _

theorem fisher_action {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (d : S → ℝ) (w : EuclideanSpace ℝ (S × A)) (s : S) (a : A) :
    logitFisher θ d w (s,a) = d s * softmaxProbability (θ s) a * (w (s,a) - logitRowMean θ w s) := by
  simp only [logitFisher, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, innerₗ_apply_apply, vector_score_inner, WithLp.ofLp_sum,
    Finset.sum_apply, PiLp.smul_apply, smul_eq_mul, vector_score_coordinate]
  rw [sum_eq_single s]
  · simp only [if_true, mul_sub, sum_sub_distrib]
    have hz := logit_row_center θ w s
    simp only [mul_ite, mul_zero, mul_one, sum_ite_eq', mem_univ, if_true]
    rw [show (∑ b, softmaxProbability (θ s) b *
        ((w (s,b) - logitRowMean θ w s) * softmaxProbability (θ s) a)) = 0 by
      simp only [← mul_assoc]
      rw [← sum_mul, hz, zero_mul]]
    ring
  · intro u _ hu
    simp [hu]
  · simp

end BanditRLProof.PolicyGradient
