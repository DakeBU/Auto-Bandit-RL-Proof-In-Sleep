import BanditRLProof.RL.EuclideanFactors
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Tactic.Positivity

/-!
Agarwal et al., June 27, 2026. Propositions 8.10 and 8.11, p. 102. Use a right inverse on
the measurement range to choose bounded representatives of the singleton values.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Every singleton evaluation of an indexed measure has the specified inner-product representation. -/
def representsLaw {F X : Type*} [MeasurableSpace X] {d : ℕ}
    (ν : F → Measure X) (β : F → EuclideanSpace ℝ (Fin d))
    (ψ : X → EuclideanSpace ℝ (Fin d)) : Prop :=
  ∀ f x, (ν f).real {x} = ⟪β f,ψ x⟫

theorem occupancy_coordinates :
  ∀ {F X : Type*} [MeasurableSpace X] [Fintype X] {d : ℕ}
    (ν : F → Measure X) (β : F → EuclideanSpace ℝ (Fin d))
    (ψ : X → EuclideanSpace ℝ (Fin d)),
    (∀ f, IsProbabilityMeasure (ν f)) → representsLaw ν β ψ →
      ∃ (u : F → EuclideanSpace ℝ (Fin d)) (B : ℝ),
        1 ≤ B ∧ (∀ f, ‖u f‖ ≤ B) ∧ representsLaw ν u ψ := by
  intro F X _ _ d ν β ψ hp hr
  classical
  let L : EuclideanSpace ℝ (Fin d) →ₗ[ℝ] (X → ℝ) :=
    { toFun := fun a x => ⟪a,ψ x⟫
      map_add' := by intro a b; ext x; exact inner_add_left _ _ _
      map_smul' := by intro c a; ext x; simp [real_inner_smul_left] }
  obtain ⟨R,hR⟩ := L.rangeRestrict.exists_rightInverse_of_surjective L.range_rangeRestrict
  let D := R.toContinuousLinearMap
  obtain ⟨c,hc0,hc⟩ := D.bound
  let v (f : F) := L.rangeRestrict (β f)
  refine ⟨fun f => D (v f),max 1 c,le_max_left _ _,?_,?_⟩
  · intro f
    haveI := hp f
    have hv : ‖v f‖ ≤ 1 := by
      change ‖L (β f)‖ ≤ 1
      apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
      intro x
      change ‖⟪β f,ψ x⟫‖ ≤ 1
      rw [← hr f x,Real.norm_eq_abs,abs_of_nonneg measureReal_nonneg]
      exact measureReal_le_one
    exact (hc (v f)).trans
      ((mul_le_of_le_one_right (by positivity) hv).trans (le_max_right _ _))
  · intro f x
    have he : L.rangeRestrict (R (v f)) = v f := DFunLike.congr_fun hR (v f)
    exact (hr f x).trans (congrArg (fun y : LinearMap.range L => y.val x) he).symm

end BanditRLProof.RL.BellmanRank
