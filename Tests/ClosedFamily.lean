import BanditRLProof.OFULScalarRegularizationBias
import BanditRLProof.RL.ClosedFamily

open MeasureTheory Set Matrix BanditRLProof.OFUL
open BanditRLProof.RL.StageConfidence

namespace Tests.ClosedFamilyCanary

theorem all_thresholds {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (X : Ω → ℝ) (h : ∀ a : ℝ, 0 < a → ∀ᵐ w ∂μ, X w ≤ a) :
    ∀ᵐ w ∂μ, X w ≤ 0 := by
  have ht := closed_family μ X (fun a : Set.Ioi (0 : ℝ) => Set.Iic a.val)
    (fun _ => isClosed_Iic) (fun a => h _ a.property)
  refine ht.mono fun w hw => ?_
  by_contra! hg
  have hh : X w ≤ X w / 2 := hw ⟨X w / 2,half_pos hg⟩
  linarith

theorem all_directions {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {d : ℕ} (X : Ω → Fin d → ℝ)
    (h : ∀ a, ∀ᵐ w ∂μ, |a ⬝ᵥ X w| ≤ euclideanLength a) :
    ∀ᵐ w ∂μ, ∀ a, |a ⬝ᵥ X w| ≤ euclideanLength a :=
  closed_family μ X (fun a => {z | |a ⬝ᵥ z| ≤ euclideanLength a})
    (fun _ => isClosed_le (continuous_const.dotProduct continuous_id).abs continuous_const) h

end Tests.ClosedFamilyCanary
