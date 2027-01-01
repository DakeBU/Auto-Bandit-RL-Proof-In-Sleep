import BanditRLProof.RL.FreshBatch
import Mathlib.Probability.Kernel.Composition.Lemmas
import Mathlib.MeasureTheory.Constructions.Pi

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
Applying the same measurable map to each member of a conditional product
batch preserves its sampling form.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem fresh_projection :
  ∀ {Ω Y Z X : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] [MeasurableSpace X] {m : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] (past : Ω → Y) (D : Ω → Fin m → Z)
    (ν : Y → Measure Z) (r : Z → X),
    (∀ y, IsProbabilityMeasure (ν y)) → freshBatch P past D ν → Measurable r →
    freshBatch P past (fun ω i => r (D ω i)) (fun y => (ν y).map r) := by
  intro Ω Y Z X _ _ _ _ m P _ past D ν r hp hf hr
  obtain ⟨K,hK,hj,he⟩ := hf
  let R := fun (z : Fin m → Z) i => r (z i)
  have hR : Measurable R := measurable_pi_lambda _ fun i => hr.comp (measurable_pi_apply i)
  haveI : IsProbabilityMeasure (P.map past) :=
    Measure.isProbabilityMeasure_map hj.measurable.fst.aemeasurable
  refine ⟨K.map R,Kernel.IsMarkovKernel.map K hR,?_,?_⟩
  · have hm : Measurable (Prod.map (id : Y → Y) R) :=
      measurable_fst.prodMk (hR.comp measurable_snd)
    rw [Measure.compProd_map hR]
    exact (MeasurePreserving.mk hm rfl).comp hj
  · filter_upwards [he] with y hy
    haveI := hp y
    haveI : IsProbabilityMeasure ((ν y).map r) := Measure.isProbabilityMeasure_map hr.aemeasurable
    rw [Kernel.map_apply _ hR,hy]
    exact Measure.pi_map_pi (μ := fun _ : Fin m => ν y) (f := fun _ => r)
      (fun _ => hr.aemeasurable)

end BanditRLProof.RL.BellmanRank
