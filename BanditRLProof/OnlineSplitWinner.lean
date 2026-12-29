import BanditRLProof.OnlineEqualSplit

/-!
Francesco Orabona, arXiv 1912.13213v10, the application after Theorem 3.17, printed pp. 27–29 and 31–32, PDF pp. 39–41 and 43–44.
The implemented two-block predictor is measurable. Its population-risk event has probability at least one minus twice the confidence parameter in the even-sample application.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineLearning BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem split_model_measurable {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f)) (n : ℕ) [NeZero n]
    (Z : ℕ → Ω → D) (hz : ∀ t < n, Measurable (Z t))
    (X : ℕ → Ω → V)
    (hx : ∀ t < n, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω)) :
    Measurable (heldOutModel f (fun i : Fin n => X i.val) n) := by
  exact measurable_held_out f hf (fun i : Fin n => X i.val) (training_outputs_measurable Z hz X hx) n

theorem train_then_validate {Ω D V : Type*} [MeasurableSpace Ω] [MeasurableSpace D] [MeasurableSpace V]
    (P : Measure Ω) [IsProbabilityMeasure P] (ρ : Measure D) [IsProbabilityMeasure ρ]
    (f : V → D → ℝ) (hf : Measurable (Function.uncurry f))
    (hb : ∀ v z, f v z ∈ Set.Icc (0:ℝ) 1) (n : ℕ) [NeZero n]
    (Z : ℕ → Ω → D) (hz : ∀ t < n, Measurable (Z t))
    (hi : iIndepFun (fun i : Fin n => Z i.val) P) (hl : ∀ t < n, P.map (Z t) = ρ)
    (X : ℕ → Ω → V)
    (hx : ∀ t < n, ∃ a : (Fin t → D) → V, Measurable a ∧ ∀ ω, X t ω = a (observationPast Z t ω))
    (R : V → ℕ → ℝ)
    (hr : ∀ (ω : Ω) (u : V),
      comparatorRegret (fun t v => f v (Z t ω)) (fun t => X t ω) u n ≤ R u n)
    (δ : ℝ) (hd : 0 < δ) (hlt : δ < 1)
    (hmin : ∃ v : V, ∀ u : V, population ρ f v + R v n / n ≤ population ρ f u + R u n / n) :
    ∃ v : V, (∀ u : V, population ρ f v + R v n / n ≤ population ρ f u + R u n / n) ∧
      let E := {p : Ω × (Fin n → D) | population ρ f (heldOutModel f (fun i : Fin n => X i.val) n p) ≤
        population ρ f v + 2 * R v n / (2*n) +
          8 * Real.sqrt (Real.log (2*n/δ) / (2*n))}
      MeasurableSet E ∧ 1 - 2 * δ ≤ (P.prod (Measure.pi (fun _ : Fin n => ρ))).real E := by
  obtain ⟨v,hv,E,_,hp,hw⟩ := split_all_winners P ρ f hf hb n Z hz hi hl X hx R hr δ hd hlt hmin
  refine ⟨v,hv,?_⟩
  intro S
  have hL : Measurable (population ρ f) := hf.stronglyMeasurable.integral_prod_right.measurable
  have hout := split_model_measurable f hf n Z hz X hx
  refine ⟨measurableSet_le (hL.comp hout) measurable_const,hp.trans (measureReal_mono ?_)⟩
  intro p h
  exact hw p h (validationIndex f (fun i : Fin n => X i.val) n p)
    (validate_by_index f (fun i : Fin n => X i.val) n p)

end BanditRL.OnlineRisk
