import BanditRLProof.RL.TieSelection

open MeasureTheory Set
open BanditRLProof.RL.UniformLoss

namespace Tests.TieSelectionCanary

theorem both_labels :
    ∃ τ : ℝ → Bool, Measurable τ ∧ ∀ b : Bool,
      ∃ w ∈ Icc (0:ℝ) 1, τ w = b := by
  obtain ⟨τ,hτ,hr⟩ := score_selection 1
  refine ⟨τ,hτ,fun b => ?_⟩
  obtain ⟨w,hw,h⟩ := hr (fun _ => b)
  exact ⟨w,hw,by simpa [level] using h 0⟩

theorem opposite_labels :
    ∃ τ : ℝ → Bool, Measurable τ ∧
      ∃ w ∈ Icc (0:ℝ) 1, τ (w*(1/2)) = false ∧ τ w = true := by
  obtain ⟨τ,hτ,hr⟩ := score_selection 2
  obtain ⟨w,hw,h⟩ := hr (fun s => decide (s.val = 1))
  refine ⟨τ,hτ,w,hw,?_,?_⟩
  · simpa [level] using h 0
  · have := h 1
    norm_num [level] at this
    exact this

end Tests.TieSelectionCanary
