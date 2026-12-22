import BanditRLProof.RL.BatchEvent
import BanditRLProof.RL.UniformApproximation

/-!
Agarwal et al., June 27, 2026. Lemma 8.14, p. 105. Lift a sectionwise uniform event to
a jointly measurable event using the history-dependent batch distribution.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem history_accuracy :
  ∀ {G Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    (m : ℕ) (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Y)
    (D : Ω → Fin m → Z) (ν : Y → Measure Z) (L : G → Z → ℝ) (a : Y → G → ℝ)
    (p b : ℝ), freshBatch P past D ν →
    (∀ y, uniformEvent (ν y) L m p b) →
    (∀ y g, (∫ z, L g z ∂ν y) = a y g) →
    MeasurableSet (batchEvent m L a b) →
    let U := {ω | ∀ g, |batchMean (L g) (D ω) - a (past ω) g| ≤ b}
    MeasurableSet U ∧ ENNReal.ofReal (1-p) ≤ P U := by
  intro G Ω Y Z _ _ _ m P _ past D ν L a p b hf hu he hm U
  obtain ⟨K,hK,hj,hprod⟩ := hf
  have hx : Measurable past := hj.measurable.fst
  haveI : IsProbabilityMeasure (P.map past) := Measure.isProbabilityMeasure_map hx.aemeasurable
  have hU : U = (fun ω => (past ω,D ω)) ⁻¹' batchEvent m L a b := rfl
  rw [hU,hj.measure_preimage hm.nullMeasurableSet,Measure.compProd_apply hm]
  refine ⟨hm.preimage hj.measurable,?_⟩
  calc
    _ = ∫⁻ _y, ENNReal.ofReal (1-p) ∂P.map past := by simp
    _ ≤ _ := by
      apply lintegral_mono_ae
      filter_upwards [hprod] with y hy
      obtain ⟨_,A,_,hA,hgood⟩ := hu y
      rw [hy]
      apply hA.trans
      apply measure_mono
      intro d hd
      change ∀ g, |batchMean (L g) d - a y g| ≤ b
      intro g
      rw [← he y g]
      exact hgood d hd g

end BanditRLProof.RL.BellmanRank
