import BanditRLProof.RL.OccupancyCoordinates
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Agarwal et al., June 27, 2026. Propositions 8.10 and 8.11, p. 102. Separate the algebraic
identity from the uniform budgets in the finite occupied space.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem occupancy_sum {F X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X]
    [Fintype X] {d : ℕ} (ν : F → Measure X) (β : F → EuclideanSpace ℝ (Fin d))
    (ψ : X → EuclideanSpace ℝ (Fin d)) (r : F → X → ℝ)
    (hp : ∀ f, IsProbabilityMeasure (ν f)) (hr : representsLaw ν β ψ) (f g : F) :
    (∫ x, r g x ∂ν f) = ⟪β f,∑ x, r g x • ψ x⟫ := by
  haveI := hp f
  rw [integral_fintype Integrable.of_finite,inner_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [hr f x,smul_eq_mul,real_inner_smul_right,mul_comm]

theorem occupancy_columns :
  ∀ {F X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] [Fintype X] {d : ℕ}
    (ν : F → Measure X) (β : F → EuclideanSpace ℝ (Fin d))
    (ψ : X → EuclideanSpace ℝ (Fin d)) (r : F → X → ℝ) (C : ℝ),
    (∀ f, IsProbabilityMeasure (ν f)) → representsLaw ν β ψ →
    let E := fun f g => ∫ x, r g x ∂ν f
    let W := fun g => ∑ x, r g x • ψ x
    (∀ f g, E f g = ⟪β f,W g⟫) ∧
    ((∀ g x, |r g x| ≤ C) →
      ∃ (u : F → EuclideanSpace ℝ (Fin d)) (B : ℝ),
        factors E u W B (max 1 (∑ x, C * ‖ψ x‖))) := by
  intro F X _ _ _ d ν β ψ r C hp hr E W
  refine ⟨occupancy_sum ν β ψ r hp hr,?_⟩
  intro hc
  obtain ⟨u,B,hB,hu,he⟩ := occupancy_coordinates ν β ψ hp hr
  refine ⟨u,B,hB,le_max_left _ _,hu,?_,occupancy_sum ν u ψ r hp he⟩
  intro g
  apply le_trans _ (le_max_right _ _)
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro x _
  rw [norm_smul,Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hc g x) (norm_nonneg _)

end BanditRLProof.RL.BellmanRank
