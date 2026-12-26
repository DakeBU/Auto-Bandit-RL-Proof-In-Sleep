import BanditRLProof.OnlineSampleBudget
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
Apply the existing empirical minimizer to a finite index set of trained models. Prove measurability of each validation score, the selected index and the returned predictor.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

def validationIndex {Ω I D V : Type*} [Fintype I] [Nonempty I]
    (f : V → D → ℝ) (X : I → Ω → V) (T : ℕ) (p : Ω × (Fin T → D)) : I :=
  empiricalWinner (fun i => f (X i p.1)) T p.2

def heldOutModel {Ω I D V : Type*} [Fintype I] [Nonempty I]
    (f : V → D → ℝ) (X : I → Ω → V) (T : ℕ) (p : Ω × (Fin T → D)) : V :=
  X (validationIndex f X T p) p.1

theorem validate_by_index {Ω I D V : Type*} [Fintype I] [Nonempty I]
    (f : V → D → ℝ) (X : I → Ω → V) (T : ℕ) (p : Ω × (Fin T → D)) (i : I) :
    sampleRisk f p.2 (heldOutModel f X T p) ≤ sampleRisk f p.2 (X i p.1) := by
  exact empirical_minimum (fun j => f (X j p.1)) T p.2 i

theorem measurable_validation_score {Ω I D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace V] [Fintype I]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (X : I → Ω → V) (hx : ∀ i, Measurable (X i)) (T : ℕ) (i : I) :
    Measurable (fun p : Ω × (Fin T → D) => sampleRisk f p.2 (X i p.1)) := by
  unfold sampleRisk empirical
  refine (Finset.measurable_fun_sum _ (fun j _ => ?_)).div_const _
  exact hf.comp (((hx i).comp measurable_fst).prodMk
    ((measurable_pi_apply j).comp measurable_snd))

theorem measurable_validation_index {Ω I D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace V] [Fintype I] [Nonempty I] [MeasurableSpace I]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (X : I → Ω → V) (hx : ∀ i, Measurable (X i)) (T : ℕ) :
    Measurable (validationIndex f X T) := by
  apply BanditRLProof.FiniteRealArgmax.measurable_choose_of_forall_measurable
    (fun p : Ω × (Fin T → D) => fun i => -sampleRisk f p.2 (X i p.1))
  exact fun i => (measurable_validation_score f hf X hx T i).neg

theorem measurable_held_out {Ω I D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace V] [Fintype I] [Nonempty I]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (X : I → Ω → V) (hx : ∀ i, Measurable (X i)) (T : ℕ) :
    Measurable (heldOutModel f X T) := by
  letI : MeasurableSpace I := ⊤
  haveI : MeasurableSingletonClass I := ⟨fun _ => trivial⟩
  have hi := measurable_validation_index f hf X hx T
  intro s hs
  have e : heldOutModel f X T ⁻¹' s =
      ⋃ i, (validationIndex f X T ⁻¹' {i}) ∩ ((fun p => X i p.1) ⁻¹' s) := by
    ext p
    simp [heldOutModel]
  rw [e]
  exact MeasurableSet.iUnion fun i =>
    (hi (measurableSet_singleton i)).inter (((hx i).comp measurable_fst) hs)

end BanditRL.OnlineRisk
