import BanditRLProof.RL.AngleCompactChoices
import Tests.AnglePhase
import Tests.AngleSection
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleCompactChoicesCanary

open BanditRLProof.RL.AngularLower Tests.AnglePhaseCanary Tests.AngleSectionCanary

theorem square_description :
    pairChoices 4 = pairVector 4 '' (Set.univ.pi (fun _ => Set.Icc 0 (2*Real.pi))) :=
  pair_image_box 4

theorem compact_odd : IsCompact (pairChoices 7) :=
  pair_choices_compact _

theorem empty_coordinates : (pairChoices 0).Nonempty :=
  pair_choices_nonempty _

theorem exact_selection (X : ℝ → List Bool → Fin 2 → ℝ)
    (hc : ∀ h, Continuous (fun ω => X ω h)) (hx : ∀ ω h, X ω h ∈ pairChoices 2) :
    ∃ A : ℝ → List Bool → Fin 1 → ℝ,
      (∀ h, Measurable (fun ω => A ω h)) ∧ (∀ ω h, pairVector 2 (A ω h) = X ω h) :=
  read_pair_policy 2 X (fun h => (hc h).measurable) hx

end Tests.AngleCompactChoicesCanary
