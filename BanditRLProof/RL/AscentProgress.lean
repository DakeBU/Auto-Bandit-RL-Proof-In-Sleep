import BanditRLProof.RL.AscentScale

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Average old advantages under the new policy to prove statewise improvement for nonnegative steps.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem ascent_row_improvement {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (he : 0 ≤ η) (θ : S → A → ℝ) (t : ℕ) (s : S) :
    let z := gradientTrajectory (logitReturn P μ γ r) η θ
    letI := (show ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) from softmax_table_markov)
    0 ≤ ∑ a, (softmaxTable (z (t+1)) s).real {a} *
      advantage P r γ (softmaxTable (z t)) (s,a) := by
  intro z
  letI : ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) := softmax_table_markov
  have h := advantage_center P (softmaxTable (z t)) γ hγ hlt r hr s
  simp only [softmax_table_mass] at h ⊢
  have hc := (mul_nonneg he (measureReal_nonneg (μ := μ) (s := {s}))).trans
    (ascent_scale P μ γ hγ hlt (softmaxTable (z t)) η he s).1
  have hz : z (t+1) s = _ := ascent_row_entry P μ γ hγ hlt r hr η θ t s
  rw [hz]
  exact ascent_row_gain (z t s) (fun a => advantage P r γ (softmaxTable (z t)) (s,a)) _ hc h

theorem monotone_ascent_values {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (he : 0 ≤ η) (θ : S → A → ℝ) (s : S) :
    let z := gradientTrajectory (logitReturn P μ γ r) η θ
    letI := (show ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) from softmax_table_markov)
    Monotone (fun t => stateValue P (softmaxTable (z t)) r γ s) := by
  intro z
  letI : ∀ y : S → A → ℝ, IsMarkovKernel (softmaxTable y) := softmax_table_markov
  apply monotone_nat_of_le_succ
  intro t
  exact state_gain P (softmaxTable (z t)) γ hγ hlt r hr (softmaxTable (z (t+1)))
    (ascent_row_improvement P μ γ hγ hlt r hr η he θ t) s

end BanditRLProof.PolicyGradient
