import BanditRLProof.RL.AngleSection
import Tests.AnglePhase
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AngleSectionCanary

open BanditRLProof.RL.AngularLower Tests.AnglePhaseCanary

theorem odd_measurable : Measurable (readPair 5) := read_pair_measurable 5

theorem coordinate_bound (x : Fin 4 → ℝ) :
    readPair 4 x 1 ∈ Set.Icc 0 (2*Real.pi) := read_pair_range 4 x 1 (Set.mem_univ _)

theorem recovers_odd (a : Fin 1 → ℝ) :
    pairVector 3 (readPair 3 (pairVector 3 a)) = pairVector 3 a :=
  read_pair_recovers 3 _ ⟨a,rfl⟩

theorem outside_set :
    (fun _ : Fin 3 => (1:ℝ)) ∉ pairChoices 3 := by
  rintro ⟨a,ha⟩
  have h := congrFun ha (pairSlots 3 (.inr 0))
  rw [pair_unused] at h
  exact zero_ne_one h

end Tests.AngleSectionCanary
