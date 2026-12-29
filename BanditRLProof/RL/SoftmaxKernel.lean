import BanditRLProof.RL.TabularSoftmax
import BanditRLProof.RL.StationaryValues
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 111–112 and 115–116.
Lift the shared normalized softmax probabilities to a Markov action kernel on countable states and finite actions. Identify singleton masses and integration against each row.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def softmaxTable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A] (θ : S → A → ℝ) : Kernel S A :=
  Kernel.ofFunOfCountable fun s =>
    ∑ a, ENNReal.ofReal (softmaxProbability (θ s) a) • Measure.dirac a

theorem softmax_table_markov {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A] (θ : S → A → ℝ) :
    IsMarkovKernel (softmaxTable θ) := by
  constructor
  intro s
  constructor
  change (∑ a, ENNReal.ofReal (softmaxProbability (θ s) a) • Measure.dirac a) Set.univ = 1
  rw [Measure.finset_sum_apply]
  simp only [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => (softmaxProbability_pos (θ s) i).le),
    softmaxProbability_sum, ENNReal.ofReal_one]

theorem softmax_table_mass {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A] (θ : S → A → ℝ)
    [MeasurableSingletonClass A] (s : S) (a : A) :
    (softmaxTable θ s).real {a} = softmaxProbability (θ s) a := by
  change ((∑ b, ENNReal.ofReal (softmaxProbability (θ s) b) • Measure.dirac b) {a}).toReal = _
  rw [Measure.finset_sum_apply, Finset.sum_eq_single a]
  · simp [ENNReal.toReal_ofReal (softmaxProbability_pos (θ s) a).le]
  · intro b _ hb
    simp [Measure.smul_apply,Measure.dirac_apply',hb]
  · simp

theorem softmax_table_integral {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Countable S]
    [MeasurableSingletonClass S] [Fintype A] [Nonempty A] (θ : S → A → ℝ)
    [MeasurableSingletonClass A] (s : S) (g : A → ℝ) :
    (∫ a, g a ∂(softmaxTable θ s)) = ∑ a, softmaxProbability (θ s) a * g a := by
  letI := softmax_table_markov θ
  rw [integral_fintype Integrable.of_finite]
  simp only [softmax_table_mass, smul_eq_mul]

end BanditRLProof.PolicyGradient
