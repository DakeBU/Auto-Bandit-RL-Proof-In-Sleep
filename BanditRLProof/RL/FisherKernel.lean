import BanditRLProof.RL.FisherAction

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–126.
The same centered differences give the bilinear form and the exact kernel. Only nonzero state weights force constant rows.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem fisher_product {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (d : S → ℝ) (u w : EuclideanSpace ℝ (S × A)) :
    inner ℝ u (logitFisher θ d w) =
      ∑ s, d s * ∑ a, softmaxProbability (θ s) a *
        ((u (s,a) - logitRowMean θ u s) * (w (s,a) - logitRowMean θ w s)) := by
  simp only [logitFisher, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.smulRight_apply, innerₗ_apply_apply, inner_sum, real_inner_smul_right,
    vector_score_inner]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [real_inner_comm _ u, vector_score_inner]
  ring

theorem fisher_symmetric {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (d : S → ℝ) (u w : EuclideanSpace ℝ (S × A)) :
    inner ℝ (logitFisher θ d u) w = inner ℝ u (logitFisher θ d w) := by
  rw [real_inner_comm, fisher_product, fisher_product]
  refine sum_congr rfl fun s _ => ?_
  congr 1
  refine sum_congr rfl fun a _ => ?_
  rw [mul_comm (w (s,a) - _)]

theorem fisher_nonnegative {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (d : S → ℝ) (hd : ∀ s, 0 ≤ d s) (w : EuclideanSpace ℝ (S × A)) :
    0 ≤ inner ℝ w (logitFisher θ d w) := by
  rw [fisher_product]
  exact sum_nonneg fun s _ => mul_nonneg (hd s) (sum_nonneg fun a _ =>
    mul_nonneg (softmaxProbability_nonneg _ _) (mul_self_nonneg _))

theorem fisher_kernel_iff {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (d : S → ℝ) (w : EuclideanSpace ℝ (S × A)) :
    logitFisher θ d w = 0 ↔ ∀ s, d s ≠ 0 → ∀ a b : A, w (s,a) = w (s,b) := by
  constructor
  · intro h s hs a b
    have eq (i : A) : w (s,i) = logitRowMean θ w s := by
      have hp := (softmaxProbability_pos (θ s) i).ne'
      have hz : logitFisher θ d w (s,i) = 0 := by rw [h]; rfl
      rw [fisher_action] at hz
      exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_left (mul_ne_zero hs hp))
    exact (eq a).trans (eq b).symm
  · intro h
    ext ⟨s,a⟩
    rw [fisher_action]
    by_cases hs : d s = 0
    · simp [hs]
    have he : logitRowMean θ w s = w (s,a) := by
      unfold logitRowMean
      simp_rw [fun i => h s hs i a]
      rw [← sum_mul, softmaxProbability_sum, one_mul]
    simp [he]

end BanditRLProof.PolicyGradient
