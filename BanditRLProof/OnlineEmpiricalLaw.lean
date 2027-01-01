import BanditRLProof.OnlineLearningFTL
import BanditRLProof.RL.FiniteHorizonTrajectory
import BanditRLProof.OnlineTrainingSample
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Remark 3.11 (partial), printed p. 29, PDF p. 41.
Uniform positions give the empirical law with multiplicities. Independent replacement draws have its product law. A permutation preserves the sum over the list.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineLearning

noncomputable section
namespace BanditRL.OnlineSampling

def dataLaw {D : Type*} [MeasurableSpace D] {N : ℕ} [NeZero N] (S : Fin N → D) :
    Measure D :=
  (PMF.uniformOfFintype (Fin N)).toMeasure.map S

theorem data_integral {D : Type*} [MeasurableSpace D] {N : ℕ} [NeZero N]
    (S : Fin N → D) (g : D → ℝ) (hg : Measurable g) :
    Integrable g (dataLaw S) ∧ (∫ z, g z ∂dataLaw S) = (∑ i, g (S i)) / (N : ℝ) := by
  have hS := measurable_of_countable S
  unfold dataLaw
  constructor
  · rw [integrable_map_measure hg.aestronglyMeasurable hS.aemeasurable]
    exact BanditRLProof.FiniteHorizonRL.integrable_of_fintype _ _ (hg.comp hS)
  · rw [integral_map hS.aemeasurable hg.aestronglyMeasurable]
    exact OnlineTraining.uniform_mean (fun i => g (S i))

theorem replacement_product {D : Type*} [MeasurableSpace D] {N : ℕ} [NeZero N]
    (S : Fin N → D) (T : ℕ) :
    MeasurePreserving (fun (a : Fin T → Fin N) (i : Fin T) => S (a i))
      (Measure.pi (fun _ : Fin T => (PMF.uniformOfFintype (Fin N)).toMeasure))
      (Measure.pi (fun _ : Fin T => dataLaw S)) := by
  unfold dataLaw
  exact measurePreserving_pi _ _ (f := fun _ => S)
    (fun _ => ⟨measurable_of_countable S, rfl⟩)

theorem fixed_order {D : Type*} {N : ℕ} (S : Fin N → D)
    (g : D → ℝ) (σ : Equiv.Perm (Fin N)) :
    ∑ i, g (S (σ i)) = ∑ i, g (S i) := by
  exact Equiv.sum_comp σ (fun i => g (S i))

end BanditRL.OnlineSampling
