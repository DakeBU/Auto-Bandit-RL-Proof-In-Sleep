import Mathlib.Probability.Kernel.Composition.MeasureCompProd
import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
Agarwal et al., June 27, 2026. After Corollary 8.8, p. 101. Shared Q episodes.
Transport a measured prefix and a transition to the selected input and
its successor.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem prefix_transition :
  ∀ {X Y Z : Type*} [MeasurableSpace X] [MeasurableSpace Y] [MeasurableSpace Z]
    (μ : Measure X) [IsProbabilityMeasure μ] (K : Kernel Y Z) [IsMarkovKernel K]
    (f : X → Y) (hf : Measurable f),
    (μ ⊗ₘ K.comap f hf).map (fun p => (f p.1,p.2)) = (μ.map f) ⊗ₘ K := by
  intro X Y Z _ _ _ μ _ K _ f hf
  have hm : Measurable (fun p : X × Z => (f p.1,p.2)) :=
    (hf.comp measurable_fst).prodMk measurable_snd
  haveI : IsProbabilityMeasure (μ.map f) := Measure.isProbabilityMeasure_map hf.aemeasurable
  ext s hs
  rw [Measure.map_apply hm hs,Measure.compProd_apply (hm hs),Measure.compProd_apply hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) hf]
  rfl

end BanditRLProof.RL.BellmanRank
