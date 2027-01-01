import BanditRLProof.OnlineIndependentValidation

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 31–32, PDF pp. 43–44.
The selected predictor competes with every training candidate at the finite-list validation radius. This is the validation part of the application after Theorem 3.17.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem on_validation_success {Ω I D V : Type*} [MeasurableSpace D] [Fintype I] [Nonempty I]
    (ρ : Measure D) (f : V → D → ℝ) (X : I → Ω → V) (T : ℕ) (ε : ℝ)
    (p : Ω × (Fin T → D)) (hp : p ∈ validationSuccess ρ f X T ε) (i : I) :
    population ρ f (heldOutModel f X T p) ≤ population ρ f (X i p.1) + ε := by
  exact hp (validationIndex f X T p) (validate_by_index f X T p) i

theorem independent_winner {Ω I D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
    [MeasurableSpace V] [Fintype I] [Nonempty I]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0:ℝ) 1)
    (X : I → Ω → V) (hx : ∀ i, Measurable (X i)) (T : ℕ)
    (ht : 0 < T) (δ : ℝ) (hd : 0 < δ) (hlt : δ < 1) :
    let E := {p : Ω × (Fin T → D) | ∀ i, population ρ f (heldOutModel f X T p) ≤
      population ρ f (X i p.1) + 2 * Real.sqrt (2 * Real.log (2 * Fintype.card I / δ) / T)}
    MeasurableSet E ∧ 1 - δ ≤ (P.prod (Measure.pi (fun _ : Fin T => ρ))).real E := by
  intro E
  have hL : Measurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right.measurable
  have hout := measurable_held_out f hf X hx T
  constructor
  · unfold E
    rw [Set.setOf_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (hL.comp hout)
      ((hL.comp ((hx i).comp measurable_fst)).add_const _)
  · refine (independent_validation P ρ f hf hb X hx T ht δ hd hlt).2.trans
      (measureReal_mono ?_)
    exact fun p hp i => on_validation_success ρ f X T _ p hp i

end BanditRL.OnlineRisk
