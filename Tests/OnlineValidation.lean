import BanditRLProof.OnlineValidation
import Tests.OnlineEmpiricalRisk
import Tests.OnlineValidationTails
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineValidationCanary

open BanditRL.OnlineRisk Tests.OnlineEmpiricalRiskCanary Tests.OnlineValidationTailsCanary

theorem one_chance_in_four :
    let a := 2 * Real.sqrt (2 * Real.log 16 / 32)
    (4:ℝ) * Real.exp (-a^2 * 32 / 8) = 1/4 := by
  have h := (validation_radius (T := 32) (n := 2) (by decide) (by decide)
    (1/4) (by norm_num) (by norm_num)).2
  norm_num at h ⊢
  exact h

theorem choose_from_data (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    let P := Measure.pi (fun _ : Fin 100 => ρ)
    ∃ E : Set (Fin 100 → Bool), MeasurableSet E ∧ 1 - 1/4 ≤ P.real E ∧
      ∀ w ∈ E, ∀ y : Bool, (∀ x, sampleRisk miss w y ≤ sampleRisk miss w x) →
        population ρ miss y ≤ univ.inf' univ_nonempty (population ρ miss) +
          2 * Real.sqrt (2 * Real.log (2 * (univ : Finset Bool).card / (1/4)) / 100) := by
  obtain ⟨h,i,l⟩ := observations ρ 100
  obtain ⟨E,hm,hp,he⟩ := theorem_3_17 _ ρ miss miss_section miss_bound tape h i l (by decide)
    univ univ_nonempty (1/4) (by norm_num) (by norm_num)
  refine ⟨E,hm,hp,fun w hw y hy => ?_⟩
  have a := (he w hw).2 y (mem_univ y)
  rw [tape_prefix_all] at a
  simpa using a (fun x _ => hy x)

theorem outside_interval :
    ¬ (∀ x z : Bool, 2 * miss x z ∈ Set.Icc (0:ℝ) 1) := by
  intro h
  have hbad := h true false
  norm_num [miss] at hbad

end Tests.OnlineValidationCanary
