import Mathlib.MeasureTheory.Measure.MeasureSpace
import Mathlib.Topology.Bases

/-!
Agarwal et al., June 27, 2026. A countability argument for the proof of Corollary A.17,
pp. 195–196. Closed conditions on a second countable target can hold simultaneously.
-/

open MeasureTheory Set

noncomputable section

namespace BanditRLProof.RL.StageConfidence

theorem closed_family :
  ∀ {Ω T ι : Type*} [MeasurableSpace Ω] [TopologicalSpace T] [SecondCountableTopology T]
    (μ : Measure Ω) (X : Ω → T) (U : ι → Set T),
    (∀ i, IsClosed (U i)) → (∀ i, ∀ᵐ w ∂μ, X w ∈ U i) →
      ∀ᵐ w ∂μ, ∀ i, X w ∈ U i := by
  intro Ω T ι m τ sc μ X U hc h
  obtain ⟨J,hcJ,hJ⟩ := TopologicalSpace.isOpen_iUnion_countable (fun i => (U i)ᶜ)
    (fun i => (hc i).isOpen_compl)
  haveI := hcJ.to_subtype
  have hgood : ∀ᵐ w ∂μ, ∀ j : ↥J, X w ∈ U j.val :=
    ae_all_iff.mpr fun j => h j.val
  refine hgood.mono fun w hw i => ?_
  by_contra hf
  have hX : X w ∈ ⋃ i, (U i)ᶜ := mem_iUnion.mpr ⟨i,hf⟩
  rw [← hJ] at hX
  obtain ⟨j,hj,hbad⟩ := mem_iUnion₂.mp hX
  exact hbad (hw ⟨j,hj⟩)

end BanditRLProof.RL.StageConfidence
