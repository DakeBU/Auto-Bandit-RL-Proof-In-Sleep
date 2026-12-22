import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Agarwal et al., June 27, 2026. Section 8.3.1, p. 98. A nonempty sample mean is
unbiased under correct coordinate marginals, in particular on a product sample.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Empirical average of the recorded real losses over a finite batch. -/
def batchMean {Z : Type*} {m : ℕ} (L : Z → ℝ) (D : Fin m → Z) : ℝ :=
  (∑ i, L (D i)) / (m : ℝ)

theorem marginal_mean {Z : Type*} [MeasurableSpace Z] {m : ℕ}
    (ν : Measure Z) (D : Measure (Fin m → Z)) (L : Z → ℝ) (hm : 0 < m)
    (hd : ∀ i, MeasurePreserving (Function.eval i) D ν) (hi : Integrable L ν) :
    Integrable (batchMean L) D ∧
      (∫ d, batchMean L d ∂D) = ∫ z, L z ∂ν := by
  have h (i : Fin m) : Integrable (fun d => L (d i)) D :=
    ((hd i).integrable_comp hi.aestronglyMeasurable).mpr hi
  have he (i : Fin m) : (∫ d, L (d i) ∂D) = ∫ z, L z ∂ν := by
    have hu := hi.aestronglyMeasurable
    rw [← (hd i).map_eq] at hu
    exact (integral_map (hd i).measurable.aemeasurable hu).symm.trans (by rw [(hd i).map_eq])
  refine ⟨(integrable_finset_sum Finset.univ fun i _ => h i).div_const _,?_⟩
  unfold batchMean
  rw [integral_div,integral_finset_sum Finset.univ fun i _ => h i]
  simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ (by positivity : (m:ℝ) ≠ 0)

theorem batch_expectation :
  ∀ {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    (L : Z → ℝ) (m : ℕ), 0 < m → Integrable L ν →
    let D := Measure.pi (fun _ : Fin m => ν)
    Integrable (batchMean L) D ∧
    (∫ d, batchMean L d ∂D) = ∫ z, L z ∂ν := by
  intro Z _ ν _ L m hm hi D
  exact marginal_mean ν D L hm (measurePreserving_eval (fun _ : Fin m => ν)) hi

end BanditRLProof.RL.BellmanRank
