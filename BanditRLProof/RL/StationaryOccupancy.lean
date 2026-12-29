import BanditRLProof.RL.FiniteStationary
import BanditRLProof.RL.DiscountedOccupancy

/-!
Corollary 1.5 and Lemma 1.6, pp. 5–6. On countable state spaces the inverse is taken on bounded functions. The finite specialization also uses the literal pair matrix.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open MeasureTheory ProbabilityTheory Matrix
open scoped Ring

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Fintype A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π] {γ : ℝ}

section CountableState

variable [Countable S] [TopologicalSpace (S × A)] [DiscreteTopology (S × A)]

theorem countable_stationary_resolvent {r : S × A → ℝ}
    (hr : ∀ z, r z ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    IsUnit (1 - γ • averageOp (transition P π)) ∧
    ∀ x, actionValue P π r γ x =
      ((1 - γ • averageOp (transition P π))⁻¹ʳ (boundedPay hr)) x := by
  exact ⟨discounted_average_unit _ hγ hlt, expected_resolvent _ hr hγ hlt⟩

theorem countable_stationary_occupation
    (hγ : 0 ≤ γ) (hlt : γ < 1) (x y : S × A) :
    IsProbabilityMeasure (occupancy (transition P π) γ x) ∧
    (1 - γ) * (((1 - γ • averageOp (transition P π))⁻¹ʳ
        (boundedPay (eventPay_bounds {y}))) x) =
      (occupancy (transition P π) γ x).real {y} ∧
    (occupancy (transition P π) γ x).real {y} =
      (1 - γ) * ∑' n : ℕ, γ ^ n *
        (marginal (transition P π) (Measure.dirac x) n).real {y} := by
  exact ⟨occupancy_probability _ hγ hlt x, normalized_inverse_event _ hγ hlt x {y},
    occupancy_real _ hγ hlt x (measurableSet_singleton y)⟩

end CountableState

variable [Fintype S] [DecidableEq S] [DecidableEq A]

theorem finite_stationary_occupation
    (hγ : 0 ≤ γ) (hlt : γ < 1) (x y : S × A) :
    IsProbabilityMeasure (occupancy (transition P π) γ x) ∧
    (1 - γ) * ((1 - γ • policyMatrix P π)⁻¹ x y) =
      (occupancy (transition P π) γ x).real {y} ∧
    (occupancy (transition P π) γ x).real {y} =
      (1 - γ) * ∑' n : ℕ, γ ^ n *
        (marginal (transition P π) (Measure.dirac x) n).real {y} := by
  have hd := measurableSet_singleton y
  have hr := eventPay_bounds {y}
  have he := congrFun (stationary_resolvent P π hr hγ hlt) x
  have hm : ((1 - γ • policyMatrix P π)⁻¹ *ᵥ ({y} : Set (S × A)).indicator 1) x =
      (1 - γ • policyMatrix P π)⁻¹ x y := by
    simp [mulVec, dotProduct, Set.indicator]
  have hprob := occupancy_real (transition P π) hγ hlt x hd
  refine ⟨occupancy_probability _ hγ hlt x, ?_, hprob⟩
  rw [← hm, ← he, hprob, actionValue,
    ← (expected_hasSum (transition P π) (Measure.dirac x) (measurable_one.indicator hd)
      hr hγ hlt).tsum_eq]
  simp only [integral_indicator_one hd]

end BanditRLProof.DiscountedRL
