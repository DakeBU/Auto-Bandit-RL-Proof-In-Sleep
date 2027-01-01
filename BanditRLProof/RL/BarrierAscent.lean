import BanditRLProof.RL.BarrierGradient

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–124.
Equations (10.5) and (10.6). Apply the return derivative to the new objective and evaluate the gradient trajectory coordinate by coordinate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem barrier_advantage {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ : ℝ) (θ : S → A → ℝ) (s : S) (a : A) :
    letI := softmax_table_markov θ
    tableGradient (barrierObjective (logitReturn P μ γ r) κ) θ s a =
      (1-γ)⁻¹ * (visits (planMass P γ μ (softmaxTable θ)) s *
        softmaxProbability (θ s) a * advantage P r γ (softmaxTable θ) (s,a)) +
        κ / (Fintype.card S : ℝ) * (1 / (Fintype.card A : ℝ) - softmaxProbability (θ s) a) := by
  letI := softmax_table_markov θ
  obtain ⟨L,hL,_⟩ := return_pairing P μ γ hγ hlt r hr θ
  rw [barrier_gradient _ _ _ hL.differentiableAt]
  unfold tableGradient
  rw [(lemma_10_2 P μ γ hγ hlt r hr θ s a).deriv]

theorem barrier_ascent_entry {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (κ η : ℝ) (θ : S → A → ℝ) (t : ℕ) (s : S) (a : A) :
    let z := gradientTrajectory (barrierObjective (logitReturn P μ γ r) κ) η θ
    letI := softmax_table_markov (z t)
    z (t+1) s a = z t s a + η *
      ((1-γ)⁻¹ * (visits (planMass P γ μ (softmaxTable (z t))) s *
        softmaxProbability ((z t) s) a * advantage P r γ (softmaxTable (z t)) (s,a)) +
        κ / (Fintype.card S : ℝ) * (1 / (Fintype.card A : ℝ) - softmaxProbability ((z t) s) a)) := by
  intro z
  letI := softmax_table_markov (z t)
  change z t s a + η * tableGradient (barrierObjective (logitReturn P μ γ r) κ) (z t) s a = _
  rw [barrier_advantage P μ γ hγ hlt r hr κ (z t) s a]

end BanditRLProof.PolicyGradient
