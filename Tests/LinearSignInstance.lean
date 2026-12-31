import BanditRLProof.RL.LinearSignInstance
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearSignInstanceCanary

open BanditRLProof.RL.AngularLower

theorem two_dimensional : signInstance 2 (pairChoices 2) (pairPrior 2) :=
  pair_sign_instance 2 (by decide)

theorem odd_instance : signInstance 5 (pairChoices 5) (pairPrior 5) :=
  pair_sign_instance 5 (by decide)

theorem scalar_excluded : ¬ signInstance 1 (pairChoices 1) (pairPrior 1) := by
  intro hi
  letI : IsProbabilityMeasure (pairPrior 1) := hi.2.2.1
  obtain ⟨w,hw⟩ := hi.2.2.2.2.exists
  obtain ⟨x,⟨a,rfl⟩,he⟩ := hw.1.1
  have h : pairVector 1 a = 0 := by
    funext i
    obtain ⟨j,rfl⟩ := (pairSlots 1).surjective i
    rcases j with (j|j)|j
    · exact Fin.elim0 j
    · exact Fin.elim0 j
    · exact pair_unused _ _ _
  rw [h] at he
  norm_num at he

end Tests.LinearSignInstanceCanary
