import BanditRLProof.RL.DiscountedReturn

/-!
Stationary Bellman consistency, Lemma 1.4, pp. 4–5. A forced initial action need not have positive probability under the stationary policy.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open MeasureTheory ProbabilityTheory

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π]

/-- Retain the current state and sample the action at that state. -/
def choose : Kernel S (S × A) := Kernel.id ×ₖ π

instance : IsMarkovKernel (choose π) := by unfold choose; infer_instance

/-- First sample the next state, then use its action law. -/
def transition : Kernel (S × A) (S × A) := choose π ∘ₖ P

instance : IsMarkovKernel (transition P π) := by unfold transition; infer_instance

def actionValue (r : S × A → ℝ) (γ : ℝ) (x : S × A) : ℝ :=
  expected (transition P π) (Measure.dirac x) r γ

def stateValue (r : S × A → ℝ) (γ : ℝ) (s : S) : ℝ :=
  expected (transition P π) (choose π s) r γ

theorem choose_apply (s : S) : choose π s = (π s).map (Prod.mk s) := by
  rw [choose, Kernel.prod_apply, Kernel.id_apply, Measure.dirac_prod]

variable [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {r : S × A → ℝ} {γ : ℝ}

theorem actionValue_bounds (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (x : S × A) : actionValue P π r γ x ∈ Set.Icc 0 ((1 - γ)⁻¹) := by
  let ν := paths (transition P π) (Measure.dirac x)
  have hi := pathReturn_integrable (measurable_of_countable r) hr hγ hlt ν
  refine ⟨integral_nonneg fun ω => (pathReturn_bounds hr hγ hlt ω).1, ?_⟩
  change (∫ ω, pathReturn r γ ω ∂ν) ≤ _
  have h := integral_mono hi (integrable_const ((1 - γ)⁻¹))
    (fun ω => (pathReturn_bounds hr hγ hlt ω).2)
  simpa using h

theorem expected_eq_integral_actionValue (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (μ : Measure (S × A)) [IsProbabilityMeasure μ] :
    expected (transition P π) μ r γ = ∫ x, actionValue P π r γ x ∂μ :=
  paths_average _ _ (pathReturn_integrable (measurable_of_countable r) hr hγ hlt _)

theorem stationary_consistency (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    (∀ s, stateValue P π r γ s = ∫ a, actionValue P π r γ (s, a) ∂(π s)) ∧
    (∀ x, actionValue P π r γ x = r x + γ * ∫ s, stateValue P π r γ s ∂(P x)) := by
  constructor
  · intro s
    rw [stateValue, expected_eq_integral_actionValue P π hr hγ hlt, choose_apply]
    exact integral_map (measurable_prodMk_left).aemeasurable
      (measurable_of_countable (actionValue P π r γ)).aestronglyMeasurable
  · intro x
    have hdir : transition P π ∘ₘ Measure.dirac x = choose π ∘ₘ P x :=
      Measure.dirac_bind (transition P π).measurable x
    have hi : Integrable (actionValue P π r γ) (choose π ∘ₘ P x) := by
      apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1 - γ)⁻¹)
      filter_upwards with y
      rw [Real.norm_of_nonneg (actionValue_bounds P π hr hγ hlt y).1]
      exact (actionValue_bounds P π hr hγ hlt y).2
    rw [actionValue, expected_step _ _ (measurable_of_countable r) hr hγ hlt, integral_dirac,
      hdir, expected_eq_integral_actionValue P π hr hγ hlt,
      integral_after_kernel _ _ hi]
    simp only [stateValue, expected_eq_integral_actionValue P π hr hγ hlt]

theorem deterministic_consistency (f : S → A) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ s =
      actionValue P (Kernel.deterministic f (measurable_of_countable f)) r γ (s, f s) := by
  rw [(stationary_consistency P _ hr hγ hlt).1 s, Kernel.deterministic_apply, integral_dirac]

end BanditRLProof.DiscountedRL
