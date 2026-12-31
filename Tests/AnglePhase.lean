import BanditRLProof.RL.AnglePhase
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.AnglePhaseCanary

open BanditRLProof.RL.AngularLower

theorem upper_axis : pairPhase 1 0 = 0 := by simp [pairPhase]

theorem negative_axis : pairPhase (-1) 0 = Real.pi := by simp [pairPhase]

theorem lower_branch : pairPhase 0 (-1) = 2*Real.pi - Real.pi/2 := by
  simp [pairPhase]

theorem off_circle_bound : pairPhase 7 (-3) ∈ Set.Icc 0 (2*Real.pi) :=
  pair_phase_range _ _

theorem negative_angle (t : ℝ) :
    Real.cos (pairPhase (Real.cos (-t)) (Real.sin (-t))) = Real.cos (-t) ∧
    Real.sin (pairPhase (Real.cos (-t)) (Real.sin (-t))) = Real.sin (-t) :=
  ⟨pair_phase_cos _,pair_phase_sin _⟩

theorem measurable_fixed : Measurable (fun y => pairPhase 0 y) :=
  pair_phase_measurable.comp (show Measurable (fun y : ℝ => ((0:ℝ),y)) from
    measurable_const.prodMk measurable_id)

end Tests.AnglePhaseCanary
