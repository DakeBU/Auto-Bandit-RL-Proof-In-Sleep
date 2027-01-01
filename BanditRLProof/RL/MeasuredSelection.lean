import Mathlib.MeasureTheory.Measure.MeasureSpace

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, pp. 100 and 107. Remove an exceptional null set
from a measurable event and keep its probability unchanged.
-/

open MeasureTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem measured_selection :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set Ω) (F : Ω → Prop),
    MeasurableSet U → (∀ᵐ ω ∂P, F ω) →
    ∃ V : Set Ω, MeasurableSet V ∧ P V = P U ∧ V ⊆ U ∧ ∀ ω ∈ V, F ω := by
  intro Ω _ P U F hu ha
  obtain ⟨N,hsub,hn,hz⟩ := exists_measurable_superset_of_null (ae_iff.mp ha)
  refine ⟨U ∩ Nᶜ,hu.inter hn.compl,measure_inter_conull (by rwa [compl_compl]),
    Set.inter_subset_left,?_⟩
  intro ω hω
  exact Classical.byContradiction (fun h => hω.2 (hsub h))

end BanditRLProof.RL.BellmanRank
