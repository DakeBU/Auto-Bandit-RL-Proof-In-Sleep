import BanditRLProof.RL.PlanningDual
import BanditRLProof.RL.PolicyIncrement
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 5–6, 19, 121.
Value and advantage bounds for the derived proof of Theorem 10.3. Start at a single state.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem start_at_point {S : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
    (s : S) (v : S → ℝ) :
    primalCost (Measure.dirac s) v = v s := by
  classical
  have he (u : S) : (Measure.dirac s).real {u} = if u = s then 1 else 0 := by
    by_cases h : u = s
    · simp [h,Measure.real]
    · simp [h,Ne.symm h,Measure.real]
  simp [primalCost,he]

theorem state_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (s : S) :
    stateValue P π r γ s ∈ Set.Icc 0 ((1-γ)⁻¹) := by
  rw [(stationary_consistency P π hr hγ hlt).1]
  refine ⟨integral_nonneg fun a => (actionValue_bounds P π hr hγ hlt (s,a)).1,?_⟩
  simpa using integral_mono (table_integrable (fun a => actionValue P π r γ (s,a)) (π s))
    (integrable_const ((1-γ)⁻¹)) (fun a => (actionValue_bounds P π hr hγ hlt (s,a)).2)

theorem advantage_bound {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (x : S × A) :
    |advantage P r γ π x| ≤ (1-γ)⁻¹ := by
  have hv := state_interval P π γ hγ hlt r hr x.1
  have hq := actionValue_bounds P π hr hγ hlt x
  unfold advantage
  exact abs_le.mpr ⟨by linarith only [hv.2,hq.1],by linarith only [hv.1,hq.2]⟩

end BanditRLProof.PolicyGradient
