import BanditRLProof.RL.LogitOccupation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Lemma 10.2 and equation (10.2). Evaluate the policy derivative on a coordinate line. At a state with positive initial probability the derivative vanishes exactly when the advantage does.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def logitReturn {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [MeasurableSingletonClass S] [Fintype A] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) (γ : ℝ)
    (r : S × A → ℝ) (θ : S → A → ℝ) : ℝ :=
  letI := softmax_table_markov θ
  expected (transition P (softmaxTable θ)) (choose (softmaxTable θ) ∘ₘ μ) r γ

theorem lemma_10_2 {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (s : S) (a : A) :
    letI := softmax_table_markov θ
    HasDerivAt (fun t : ℝ => logitReturn P μ γ r (θ + t • logitUnit s a))
      ((1-γ)⁻¹ * (visits (planMass P γ μ (softmaxTable θ)) s *
        softmaxProbability (θ s) a * advantage P r γ (softmaxTable θ) (s,a))) 0 := by
  letI : ∀ z : S → A → ℝ, IsMarkovKernel (softmaxTable z) := softmax_table_markov
  let l := fun t : ℝ => θ + t • logitUnit s a
  have hl : HasDerivAt l (logitUnit s a) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (logitUnit s a)).const_add θ
  let D := fun x : S × A => fderiv ℝ (fun z => (softmaxTable z x.1).real {x.2}) θ
  have h := score_advantage_derivative P μ γ hγ hlt r hr softmaxTable θ D (logit_entry θ)
  have h0 : l 0 = θ := by simp [l]
  have hd : HasFDerivAt (logitReturn P μ γ r)
      ((1-γ)⁻¹ • ∑ x, planMass P γ μ (softmaxTable θ) x •
        (advantage P r γ (softmaxTable θ) x • supportedScore softmaxTable θ x)) (l 0) := by
    rw [h0]
    exact h
  have hc := hd.comp_hasDerivAt 0 hl
  simp only [ContinuousLinearMap.smul_apply,ContinuousLinearMap.sum_apply,
    smul_eq_mul] at hc
  rw [logit_occupation P μ γ hγ hlt r hr θ s a] at hc
  exact hc

theorem covered_logit_zero {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) (s : S) (a : A) (hs : 0 < μ.real {s}) :
    letI := softmax_table_markov θ
    deriv (fun t : ℝ => logitReturn P μ γ r (θ + t • logitUnit s a)) 0 = 0 ↔
      advantage P r γ (softmaxTable θ) (s,a) = 0 := by
  letI := softmax_table_markov θ
  have hd := (lemma_10_2 P μ γ hγ hlt r hr θ s a).deriv
  have hv := visit_positive P (softmaxTable θ) μ γ hγ hlt s hs
  rw [hd]
  simp only [mul_eq_zero,inv_eq_zero,(sub_pos.mpr hlt).ne',hv.ne',
    (softmaxProbability_pos (θ s) a).ne',false_or]

end BanditRLProof.PolicyGradient
