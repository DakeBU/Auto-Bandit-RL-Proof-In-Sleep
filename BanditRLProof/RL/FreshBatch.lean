import BanditRLProof.RL.HistoryMean
import BanditRLProof.RL.BatchExpectation

/-!
Agarwal et al., June 27, 2026. Algorithm 8, pp. 99 and 104. Condition the batch mean on
the recorded past. Only within-batch product sampling is used.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Joint law of a measured history and a batch whose conditional kernel is almost surely the stated product. -/
def freshBatch {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    {m : ℕ} (P : Measure Ω) (past : Ω → Y) (D : Ω → Fin m → Z)
    (ν : Y → Measure Z) : Prop :=
  ∃ K : Kernel Y (Fin m → Z), IsMarkovKernel K ∧
    MeasurePreserving (fun ω => (past ω,D ω)) P ((P.map past) ⊗ₘ K) ∧
    ∀ᵐ y ∂P.map past, K y = Measure.pi (fun _ : Fin m => ν y)

theorem batch_measurable {Z : Type*} [MeasurableSpace Z] {L : Z → ℝ} (hm : Measurable L)
    (m : ℕ) : Measurable (batchMean (m := m) L) :=
  (Finset.measurable_sum Finset.univ fun i _ => hm.comp (measurable_pi_apply i)).div_const _

theorem batch_integrable {Ω Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Z]
    {m : ℕ} {P : Measure Ω} [IsProbabilityMeasure P] {D : Ω → Fin m → Z} {L : Z → ℝ}
    (hd : Measurable D) (hi : ∀ (ρ : Measure Z) [IsProbabilityMeasure ρ], Integrable L ρ) :
    Integrable (batchMean L ∘ D) P := by
  have hv (i : Fin m) : Integrable (fun ω => L (D ω i)) P := by
    have he := (measurable_pi_apply i).comp hd
    haveI := Measure.isProbabilityMeasure_map (μ := P) he.aemeasurable
    exact (hi (P.map (Function.eval i ∘ D))).comp_measurable he
  exact (integrable_finset_sum Finset.univ (fun i _ => hv i)).div_const _

theorem fresh_mean :
  ∀ {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Y)
    (D : Ω → Fin m → Z) (ν : Y → Measure Z) (L : Z → ℝ), 0 < m →
    (∀ y, IsProbabilityMeasure (ν y)) → freshBatch P past D ν →
    Measurable L → (∀ (ρ : Measure Z) [IsProbabilityMeasure ρ], Integrable L ρ) →
    Integrable (batchMean L ∘ D) P ∧
    P[batchMean L ∘ D | MeasurableSpace.comap past ‹MeasurableSpace Y›] =ᵐ[P]
      fun ω => ∫ z, L z ∂ν (past ω) := by
  intro Ω Y Z _ _ _ m P _ past D ν L hm hp hf hl hi
  obtain ⟨K,hK,hj,he⟩ := hf
  have hx : Measurable past := hj.measurable.fst
  have hv := batch_integrable (D := D) (P := P) hj.measurable.snd hi
  refine ⟨hv,(history_mean P past D K (batchMean L) hj (batch_measurable hl m) hv).trans ?_⟩
  filter_upwards [ae_of_ae_map hx.aemeasurable he] with ω hw
  haveI := hp (past ω)
  rw [hw]
  exact (batch_expectation (ν (past ω)) L m hm (hi _)).2

end BanditRLProof.RL.BellmanRank
