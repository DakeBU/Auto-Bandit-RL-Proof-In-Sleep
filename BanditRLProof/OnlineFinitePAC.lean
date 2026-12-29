import BanditRLProof.OnlineSampleBudget

/-!
Francesco Orabona, arXiv 1912.13213v10, Definition 3.16 and an application of Theorem 3.17, printed pp. 29–32, PDF pp. 41–44.
A consequence of Theorem 3.17. Every nonempty finite parameter class with measurable loss sections in the unit interval has a deterministic proper agnostic learner.
-/

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace BanditRL.OnlineRisk

theorem winner_accuracy {D V : Type*} [MeasurableSpace D] [Fintype V] [Nonempty V]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1)
    (ε δ : ℝ) (he : 0 < ε) (hd : 0 < δ) (hlt : δ < 1)
    (ρ : Measure D) [IsProbabilityMeasure ρ] (T : ℕ) (ht : finiteSampleBudget (Fintype.card V) ε δ ≤ T) :
    let E := {z | excessRisk ρ f (empiricalWinner f T z) ≤ ε}
    MeasurableSet E ∧ 1 - δ ≤ (Measure.pi (fun _ : Fin T => ρ)).real E := by
  intro E
  obtain ⟨hp, bound⟩ := sufficient_budget Fintype.card_pos ε δ he hd hlt T ht
  obtain ⟨B, _, hB, good⟩ := validation_product ρ f hf hb T hp univ univ_nonempty δ hd hlt
  refine ⟨measurable_error ρ f hf T ε, hB.trans (measureReal_mono ?_)⟩
  intro z hz
  have h := good z hz (empiricalWinner f T z) (mem_univ _) (fun x _ => empirical_minimum f T z x)
  change excessRisk ρ f (empiricalWinner f T z) ≤ ε
  rw [excessRisk, finite_floor, sub_le_iff_le_add']
  rw [card_univ] at h
  exact h.trans (add_le_add_right bound _)

theorem finite_agnostic {D V : Type*} [MeasurableSpace D] [Fintype V] [Nonempty V]
    (f : V → D → ℝ) (hf : ∀ x, Measurable (f x)) (hb : ∀ x z, f x z ∈ Set.Icc (0 : ℝ) 1) :
    realAgnosticPAC f := by
  exact ⟨hf, fun ρ _ => risk_well_defined ρ f hf hb, empiricalWinner f,
    finiteSampleBudget (Fintype.card V),
    fun ε δ he hd hlt ρ _ T ht => winner_accuracy f hf hb ε δ he hd hlt ρ T ht⟩

end BanditRL.OnlineRisk
