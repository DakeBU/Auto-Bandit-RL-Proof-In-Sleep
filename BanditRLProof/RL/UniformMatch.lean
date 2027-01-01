import Mathlib.Probability.Distributions.Uniform
import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
Agarwal et al., June 27, 2026. Equation (8.3), p. 99. On a finite action set the inverse
mass on one selected action reproduces its value under any nonnegative test.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The uniform probability measure on the finite action set. -/
def uniformActions (A : Type*) [MeasurableSpace A] [Fintype A] [Nonempty A] :
    Measure A := (PMF.uniformOfFintype A).toMeasure

/-- Inverse uniform mass on a matching action, zero on every other action. -/
def matchMass {A : Type*} [Fintype A] (b a : A) : ℝ≥0∞ :=
  Set.indicator {b} (fun _ => (Fintype.card A : ℝ≥0∞)) a

theorem match_finite {A : Type*} [Fintype A] (b a : A) : matchMass b a < ∞ := by
  by_cases he : a = b <;> simp [matchMass,he]

theorem uniform_match :
  ∀ {A : Type*} [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (b : A),
    IsProbabilityMeasure (uniformActions A) ∧
    uniformActions A {b} = 1 / (Fintype.card A : ℝ≥0∞) ∧
    ∀ F : A → ℝ≥0∞, (∫⁻ a, matchMass b a * F a ∂uniformActions A) = F b := by
  intro A _ _ _ _ b
  have hu : uniformActions A {b} = (Fintype.card A : ℝ≥0∞)⁻¹ := by
    rw [uniformActions,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply]
  refine ⟨by unfold uniformActions; infer_instance,by rw [one_div,hu],?_⟩
  intro F
  rw [lintegral_fintype, Finset.sum_eq_single_of_mem b (Finset.mem_univ b)]
  · have hn : (Fintype.card A : ℝ≥0∞) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
    rw [hu,mul_right_comm,matchMass,Set.indicator_of_mem (Set.mem_singleton b),
      ENNReal.mul_inv_cancel hn (ENNReal.natCast_ne_top _),one_mul]
  · intro a _ ha
    simp [matchMass,ha]

end BanditRLProof.RL.BellmanRank
