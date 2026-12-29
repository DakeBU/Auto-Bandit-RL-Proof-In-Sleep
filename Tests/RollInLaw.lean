import BanditRLProof.RL.RollInLaw

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.RollInLawCanary

theorem fixed_start {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (s : S) (π : ℕ → S → A) (hm : ∀ h, Measurable (π h)) :
    pairLaw M (Measure.dirac s) π 0 = Measure.dirac (s,π 0 s) := by
  rw [pairLaw,stateLaw]
  exact Measure.map_dirac' (f := fun y => (y,π 0 y)) (measurable_id.prodMk (hm 0)) s

theorem after_transition {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (s : S) (π : ℕ → S → A) (hm : ∀ h, Measurable (π h)) :
    IsProbabilityMeasure (pairLaw M (Measure.dirac s) π 1) ∧
      (pairLaw M (Measure.dirac s) π 1).map Prod.fst = M.P 0 (s,π 0 s) := by
  obtain ⟨_,hp,he⟩ := occupancy_laws M (Measure.dirac s) π hm 1
  refine ⟨hp,he.trans ?_⟩
  change M.P 0 ∘ₘ pairLaw M (Measure.dirac s) π 0 = _
  rw [fixed_start M s π hm]
  exact Measure.dirac_bind (M.P 0).measurable _

end Tests.RollInLawCanary
