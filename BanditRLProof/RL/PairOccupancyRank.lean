import BanditRLProof.RL.OccupancyColumns
import BanditRLProof.RL.BoundedStepMean
import BanditRLProof.RL.ActionBellmanRank

/-!
Agarwal et al., June 27, 2026. Sufficient repair for Proposition 8.10, p. 102. A finite
state-action space and a common score cap give the Q rank implication.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem pair_occupancy_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype S] [MeasurableSingletonClass S] [Fintype A] [MeasurableSingletonClass A]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H d : ℕ)
    (Q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A) (B : ℝ),
    (∀ g, consistent H (Q g) (π g)) → (∀ g h, h < H → ∀ x, |Q g h x| ≤ B) →
    (∀ h < H, ∃ (β : F → EuclideanSpace ℝ (Fin d))
      (ψ : S × A → EuclideanSpace ℝ (Fin d)),
        representsLaw (fun f => pairLaw M μ (π f) h) β ψ) →
    qRank M μ H d Q π := by
  intro S A F _ _ _ _ _ _ _ M μ hp H d Q π B hc hb hocc
  refine ⟨hp,hc,?_,?_⟩
  · intro h hh f g
    exact (loss_integrable M H h hh (Q g) (π g) B (hc g) (hb g)).2 _
      (observation_probability M μ h (π f) (π f) (hc f).1 ((hc f).1 h))
  · intro h hh
    obtain ⟨β,ψ,hr⟩ := hocc h hh
    let ν := fun f => pairLaw M μ (π f) h
    let r := fun g x => stepMean M H h (Q g) x
    have hp' (f) : IsProbabilityMeasure (ν f) := (occupancy_laws M μ (π f) (hc f).1 h).2.1
    have hu (g x) : |r g x| ≤ 2*B+1 :=
      bounded_step_mean M H h (Q g) (π g) B hh (hc g) (hb g) _
    obtain ⟨u,b,hf⟩ := (occupancy_columns ν β ψ r (2*B+1) hp' hr).2 hu
    exact ⟨u,_,b,_,hf⟩

end BanditRLProof.RL.BellmanRank
