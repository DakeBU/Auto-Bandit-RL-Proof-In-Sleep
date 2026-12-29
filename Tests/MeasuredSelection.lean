import BanditRLProof.RL.MeasuredSelection

open MeasureTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.MeasuredSelectionCanary

theorem everywhere {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (U : Set Ω)
    (hu : MeasurableSet U) : ∃ V ⊆ U, MeasurableSet V ∧ P V = P U := by
  obtain ⟨V,hv,hp,hs,_⟩ := measured_selection P U (fun _ => True) hu
    (Filter.Eventually.of_forall (fun _ => trivial))
  exact ⟨V,hs,hv,hp⟩

theorem exclude_point {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (x : Ω) (hx : P {x} = 0) :
    ∃ V : Set Ω, MeasurableSet V ∧ x ∉ V ∧ P V = P Set.univ := by
  have ha : ∀ᵐ y ∂P, y ≠ x := by rw [ae_iff]; simpa using hx
  obtain ⟨V,hv,hp,_,hf⟩ := measured_selection P _ _ MeasurableSet.univ ha
  exact ⟨V,hv,fun h => hf x h rfl,hp⟩

end Tests.MeasuredSelectionCanary
