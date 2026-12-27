import BanditRLProof.RL.TableDerivative
import BanditRLProof.RL.GradientScore

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–126.
Represent the existing kernel on the Euclidean parameter space. Recover its genuine log gradient and each coordinate.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def vectorPolicy {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (x : EuclideanSpace ℝ (S × A)) : Kernel S A :=
  softmaxTable (fun s a => x (s,a))

theorem table_objective_differentiable {S A : Type*} [Fintype S] [Fintype A]
    (J : (S → A → ℝ) → ℝ) (θ : S → A → ℝ) (h : DifferentiableAt ℝ J θ) :
    DifferentiableAt ℝ (tableObjective J) (tableVector θ) := by
  let T : EuclideanSpace ℝ (S × A) → (S → A → ℝ) := fun y s a => y (s,a)
  have ht : Differentiable ℝ T := by
    refine differentiable_pi.mpr fun s => differentiable_pi.mpr fun a => ?_
    exact (EuclideanSpace.proj (𝕜 := ℝ) (s,a)).differentiable
  have hh : DifferentiableAt ℝ J (T (tableVector θ)) := h
  exact hh.comp _ (ht _)

theorem vector_log_gradient {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (θ : S → A → ℝ) (s : S) (a : A) :
    HasGradientAt (tableObjective (fun z => Real.log (softmaxProbability (z s) a)))
      (scoreVector vectorPolicy (tableVector θ) (s,a)) (tableVector θ) := by
  letI : ∀ x : EuclideanSpace ℝ (S × A), IsMarkovKernel (vectorPolicy x) :=
    fun _ => softmax_table_markov _
  have he (u : EuclideanSpace ℝ (S × A)) :
      (vectorPolicy u s).real {a} = softmaxProbability (fun b => u (s,b)) a :=
    softmax_table_mass _ _ _
  have hd : DifferentiableAt ℝ (fun x : EuclideanSpace ℝ (S × A) =>
      (vectorPolicy x s).real {a}) (tableVector θ) := by
    simp only [he]
    apply table_objective_differentiable (fun z => softmaxProbability (z s) a) θ
    exact (differentiable_pi.mp (differentiable_pi.mp
      (tabular_policy (S := S) (A := A)) s) a) θ
  have hp : 0 < (vectorPolicy (tableVector θ) s).real {a} := by
    rw [he]
    exact softmaxProbability_pos _ _
  have hg := log_gradient vectorPolicy (tableVector θ) (s,a) hd hp
  simp only [he] at hg
  exact hg

theorem vector_score_coordinate {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    [DecidableEq S] [DecidableEq A]
    (θ : S → A → ℝ) (s : S) (a : A) (u : S) (b : A) :
    (scoreVector vectorPolicy (tableVector θ) (s,a)) (u,b) =
      if s = u then (if a = b then 1 else 0) - softmaxProbability (θ s) b else 0 := by
  have h := vector_log_gradient θ s a
  rw [← h.gradient, gradient_table_vector _ θ h.differentiableAt]
  exact (logit_log_derivative θ u b s a).deriv

end BanditRLProof.PolicyGradient
