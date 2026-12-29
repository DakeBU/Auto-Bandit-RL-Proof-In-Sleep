import BanditRLProof.RL.AdvantageLimit

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 5–6, 19, 121.
Evaluate the performance difference against a fixed optimizer before passing to the limit.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem limiting_difference {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : ℕ → Kernel S A) [∀ t, IsMarkovKernel (π t)]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (v : S → ℝ) (hv : ∀ s, Tendsto (fun t => stateValue P (π t) r γ s) atTop (𝓝 (v s)))
    (b : S × A → ℝ) (hb : ∀ x, Tendsto (fun t => advantage P r γ (π t) x) atTop (𝓝 (b x)))
    (σ : Kernel S A) [IsMarkovKernel σ] (s : S) :
    stateValue P σ r γ s - v s =
      (∑ x, planMass P γ (Measure.dirac s) σ x * b x) / (1-γ) := by
  let d := planMass P γ (Measure.dirac s) σ
  have h (t : ℕ) : stateValue P σ r γ s - stateValue P (π t) r γ s =
      (∑ x, d x * advantage P r γ (π t) x) / (1-γ) := by
    simpa only [start_at_point] using
      stationary_difference P r γ (Measure.dirac s) σ hr hγ hlt (π t)
  have lhs := (tendsto_const_nhds (x := stateValue P σ r γ s)).sub (hv s)
  have rhs := (tendsto_finset_sum univ fun x _ =>
    (tendsto_const_nhds (x := d x)).mul (hb x)).div_const (1-γ)
  exact tendsto_nhds_unique_of_eventuallyEq lhs rhs (Eventually.of_forall h)

theorem limiting_optimality {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : ℕ → Kernel S A) [∀ t, IsMarkovKernel (π t)]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (v : S → ℝ) (hv : ∀ s, Tendsto (fun t => stateValue P (π t) r γ s) atTop (𝓝 (v s)))
    (b : S × A → ℝ) (hb : ∀ x, Tendsto (fun t => advantage P r γ (π t) x) atTop (𝓝 (b x)))
    (hn : ∀ x, b x ≤ 0) :
    v = topV P r γ := by
  obtain ⟨f,hf,_⟩ := DiscountedRL.simultaneous P r γ hr hγ hlt inferInstance
  let σ := Kernel.deterministic f (measurable_of_countable f)
  funext s
  apply le_antisymm
  · exact le_of_tendsto (hv s) (Eventually.of_forall fun t =>
      state_ceiling P (π t) γ hγ hlt r hr s)
  · have eq : stateValue P σ r γ s = topV P r γ s := (hf s).1.trans (hf s).2
    rw [← eq, ← sub_nonpos, limiting_difference P π γ hγ hlt r hr v hv b hb σ s]
    have h := (average_flow P σ hγ hlt (Measure.dirac s)).1.1
    exact div_nonpos_of_nonpos_of_nonneg
      (sum_nonpos fun x _ => mul_nonpos_of_nonneg_of_nonpos (h x) (hn x)) (sub_pos.mpr hlt).le

end BanditRLProof.PolicyGradient
