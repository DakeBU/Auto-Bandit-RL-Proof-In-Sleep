import BanditRLProof.RL.TableGradient

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Equation (10.3). Identify the differential of the true return and evaluate every gradient step.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def gradientTrajectory {S A : Type*} [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (η : ℝ) (θ : S → A → ℝ) : ℕ → S → A → ℝ
  | 0 => θ
  | n+1 =>
    let z := gradientTrajectory J η θ n
    z + η • tableGradient J z

theorem return_pairing {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (θ : S → A → ℝ) :
    ∃ L : (S → A → ℝ) →L[ℝ] ℝ, HasFDerivAt (logitReturn P μ γ r) L θ ∧
      ∀ v, L v = ∑ s, ∑ a, tableGradient (logitReturn P μ γ r) θ s a * v s a := by
  letI : ∀ z : S → A → ℝ, IsMarkovKernel (softmaxTable z) := softmax_table_markov
  let D := fun x : S × A => fderiv ℝ (fun z => (softmaxTable z x.1).real {x.2}) θ
  have h := score_advantage_derivative P μ γ hγ hlt r hr softmaxTable θ D (logit_entry θ)
  exact ⟨_, h, table_pairing (logitReturn P μ γ r) θ _ h⟩

theorem gradient_trajectory_entry {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    [DecidableEq S] [DecidableEq A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (θ : S → A → ℝ) (t : ℕ) (s : S) (a : A) :
    let z := gradientTrajectory (logitReturn P μ γ r) η θ
    letI := softmax_table_markov (z t)
    z (t+1) s a = z t s a + (η * (1-γ)⁻¹ * visits (planMass P γ μ (softmaxTable (z t))) s) *
      (softmaxProbability (z t s) a * advantage P r γ (softmaxTable (z t)) (s,a)) := by
  intro z
  letI := softmax_table_markov (z t)
  change z t s a + η * tableGradient (logitReturn P μ γ r) (z t) s a = _
  unfold tableGradient
  rw [(lemma_10_2 P μ γ hγ hlt r hr (z t) s a).deriv]
  ring

theorem zero_trajectory {S A : Type*} [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (θ : S → A → ℝ) (t : ℕ) :
    gradientTrajectory J 0 θ t = θ := by
  induction t with
  | zero => rfl
  | succ t ih => simp [gradientTrajectory,ih]

end BanditRLProof.PolicyGradient
