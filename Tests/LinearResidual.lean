import BanditRLProof.RL.LinearResidual

open MeasureTheory Set Matrix
open BanditRLProof.RL.StageConfidence

namespace Tests.LinearResidualCanary

theorem zero_response {Ω S : Type*} [m : MeasurableSpace Ω] [TopologicalSpace S]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (y : ℕ → Ω → S) :
    ∀ i, μ[fun w => (0 : BoundedContinuousFunction S ℝ) (y i w) - (0 : Fin 0 → ℝ) ⬝ᵥ 0
      | F i] =ᵐ[μ] 0 := by
  have h := residual_control μ F (fun _ _ => (0 : Fin 0 → ℝ)) y {0} (fun _ => 0) 0
    le_rfl (by simp) (fun _ _ => stronglyMeasurable_const)
    (by intro f hf i; simp only [mem_singleton_iff] at hf; subst f; exact stronglyMeasurable_const)
    (by intro f hf i; simp only [mem_singleton_iff] at hf; subst f; simp [condExp_const (F.le i)])
  exact fun i => (h.1 0 (mem_singleton _) i).2.1

theorem identical_inputs {Ω : Type*} [m : MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) (X : Ω → ℝ)
    (hX : Integrable X μ) :
    ∀ᵐ w ∂μ, |(μ[X | F 0]) w - (μ[X | F 0]) w| ≤ 0 :=
  conditional_distance μ (F.le 0) X X hX hX 0 (by simp)

end Tests.LinearResidualCanary
