import BanditRLProof.RL.LogitUnit

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Proof of Lemma 10.2. Factor joint occupation into a state weight and an action law. The mean advantage vanishes in each row.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem centered_indicator {A : Type*} [Fintype A] [DecidableEq A]
    (p f : A → ℝ) (hf : ∑ b, p b * f b = 0) (a : A) :
    (∑ b, p b * f b * ((if b = a then 1 else 0) - p a)) = p a * f a := by
  simp only [mul_sub,sum_sub_distrib,← sum_mul,hf,zero_mul,sub_zero]
  simp

theorem logit_occupation {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (s : S) (a : A) :
    letI := softmax_table_markov θ
    (∑ x : S × A, planMass P γ μ (softmaxTable θ) x *
        (advantage P r γ (softmaxTable θ) x * supportedScore softmaxTable θ x (logitUnit s a))) =
      visits (planMass P γ μ (softmaxTable θ)) s *
        softmaxProbability (θ s) a * advantage P r γ (softmaxTable θ) (s,a) := by
  letI := softmax_table_markov θ
  let d := planMass P γ μ (softmaxTable θ)
  let f := fun b => advantage P r γ (softmaxTable θ) (s,b)
  have hz : ∑ b, softmaxProbability (θ s) b * f b = 0 := by
    simpa only [softmax_table_mass] using advantage_center P (softmaxTable θ) γ hγ hlt r hr s
  rw [Fintype.sum_prod_type,Finset.sum_eq_single s]
  · simp only [logit_score,ite_true,discounted_factor P (softmaxTable θ) μ γ hγ hlt,
      softmax_table_mass]
    have hh := congrArg (fun z : ℝ => visits d s * z)
      (centered_indicator (softmaxProbability (θ s)) f hz a)
    dsimp only at hh
    rw [Finset.mul_sum] at hh
    simpa only [d,f,mul_assoc] using hh
  · intro u _ hu
    simp [logit_score,hu]
  · simp

end BanditRLProof.PolicyGradient
