import BanditRLProof.RL.FiniteLoss

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.FiniteLossCanary

theorem zero_bound {Z : Type*} [MeasurableSpace Z] (ν : Measure Z)
    [IsProbabilityMeasure ν] :
    ∃ E : Set (Fin 1 → Z), MeasurableSet E ∧
      ENNReal.ofReal (1-1/2) ≤ Measure.pi (fun _ : Fin 1 => ν) E ∧
      ∀ D ∈ E, deviation ν (fun _ => 0) D ≤ 0 := by
  obtain ⟨E,hm,hp,h⟩ := finite_class ν 1 0 (1/2) (fun (_ : Unit) _ => 0) one_pos le_rfl
    (by norm_num) (by norm_num) (fun _ => measurable_const) (by simp)
  refine ⟨E,hm,hp,fun D hD => ?_⟩
  simpa using h D hD

theorem binary_loss (ν : Measure Bool) [IsProbabilityMeasure ν] :
    ∃ E : Set (Fin 4 → Bool), MeasurableSet E ∧
      ENNReal.ofReal (1-1/4) ≤ Measure.pi (fun _ : Fin 4 => ν) E ∧
      ∀ D ∈ E, (⨆ g : Bool, deviation ν (fun z => if z = g then (1:ℝ) else -1) D) ≤
        Real.sqrt (2 * Real.log 16 / 4) := by
  have h := finite_class ν 4 1 (1/4) (fun g z : Bool => if z = g then (1:ℝ) else -1)
    (by decide) zero_le_one (by norm_num) (by norm_num)
    (fun _ => measurable_of_finite _) (by intro g z; dsimp only; split <;> norm_num)
  norm_num at h ⊢
  exact h

end Tests.FiniteLossCanary
