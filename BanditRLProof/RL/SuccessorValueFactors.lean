import BanditRLProof.RL.TransitionRow
import BanditRLProof.RL.OccupancyColumns

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. The weighted successor feature sum
represents bounded state tests under the actual next state law.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem successor_value_factors :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype S]
    [MeasurableSingletonClass S] {d : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H h : ℕ)
    (φ : ℕ → S × A → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → S → EuclideanSpace ℝ (Fin d)) (B c : ℝ) (π : F → ℕ → S → A)
    (r : F → S → ℝ),
    h < H → normalizedTransitions M H φ ψ B → (∀ f i, Measurable (π f i)) →
    1 ≤ c → (∀ g s, |r g s| ≤ c) →
    factors (fun f g => ∫ s, r g s ∂stateLaw M μ (π f) (h+1))
      (fun f => ∫ x, φ h x ∂pairLaw M μ (π f) h)
      (fun g => ∑ s, r g s • ψ h s) 1 (B*c) := by
  intro S A F _ _ _ _ d M μ hp H h φ ψ B c π r hh ht hm hc hb
  obtain ⟨hn,hr⟩ := transition_row M μ H h φ ψ B π hh ht hm
  refine ⟨le_rfl,one_le_mul_of_one_le_of_one_le ht.1 hc,hn,?_,?_⟩
  · intro g
    exact (ht.2 h hh).2.2.2 _ c (zero_le_one.trans hc) (hb g)
  · exact occupancy_sum _ _ _ r
      (fun f => (occupancy_laws M μ (π f) (hm f) (h+1)).1) hr

end BanditRLProof.RL.BellmanRank
