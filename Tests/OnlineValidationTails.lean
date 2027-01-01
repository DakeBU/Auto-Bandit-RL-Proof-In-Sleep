import BanditRLProof.OnlineValidationTails
import Tests.OnlineEmpiricalRisk
import Mathlib.Tactic

open MeasureTheory ProbabilityTheory Finset Filter
open BanditRL.OnlineTraining BanditRL.OnlineSampling

noncomputable section
namespace Tests.OnlineValidationTailsCanary

open BanditRL.OnlineRisk Tests.OnlineEmpiricalRiskCanary

def tape {n : ℕ} (i : ℕ) (w : Fin n → Bool) : Bool :=
  if h : i < n then w ⟨i,h⟩ else false

theorem observations (ρ : Measure Bool) [IsProbabilityMeasure ρ] (n : ℕ) :
    let P := Measure.pi (fun _ : Fin n => ρ)
    (∀ i < n, Measurable (tape (n := n) i)) ∧
    iIndepFun (fun j : Fin n => tape j.val) P ∧
    ∀ i < n, P.map (tape i) = ρ := by
  intro P
  have e (i) (hi : i < n) : tape (n := n) i = fun w => w ⟨i,hi⟩ := by
    funext w
    simp [tape, hi]
  refine ⟨fun i hi => e i hi ▸ ?_, ?_, ?_⟩
  · exact measurable_pi_apply _
  · have eq : (fun j : Fin n => tape (n := n) j.val) = fun j w => w j := by
      funext j
      exact e j.val j.isLt
    rw [eq]
    exact iIndepFun_pi (μ := fun _ : Fin n => ρ) (X := fun _ => id) (fun _ => aemeasurable_id)
  · intro i hi
    rw [e i hi]
    exact (measurePreserving_eval (fun _ : Fin n => ρ) ⟨i,hi⟩).map_eq

theorem tape_prefix_all {n : ℕ} (w : Fin n → Bool) : observationPast tape n w = w := by
  ext i
  simp [observationPast, tape, i.isLt]

theorem fixed_eight (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    (Measure.pi (fun _ : Fin 8 => ρ)).real {w | (1:ℝ)/2 <
      |population ρ miss false - sampleRisk miss w false|} ≤ 2 * Real.exp (-1) := by
  obtain ⟨h,i,l⟩ := observations ρ 8
  have t := fixed_tail _ ρ miss miss_section miss_bound tape h i l (by decide) false 1 zero_le_one
  simpa [tape_prefix_all] using t

theorem pair_tail (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    (Measure.pi (fun _ : Fin 16 => ρ)).real {w | ∃ x : Bool, (1:ℝ)/2 <
      |population ρ miss x - sampleRisk miss w x|} ≤ 4 * Real.exp (-2) := by
  obtain ⟨h,i,l⟩ := observations ρ 16
  have t := (uniform_tail _ ρ miss miss_section miss_bound tape h i l (by decide)
    univ 1 zero_le_one).2
  norm_num [tape_prefix_all] at t ⊢
  exact t

theorem no_candidates (ρ : Measure Bool) [IsProbabilityMeasure ρ] :
    (Measure.pi (fun _ : Fin 2 => ρ)).real {w | ∃ x ∈ (∅ : Finset Bool),
      0 < |population ρ miss x - sampleRisk miss w x|} = 0 := by
  simp

end Tests.OnlineValidationTailsCanary
