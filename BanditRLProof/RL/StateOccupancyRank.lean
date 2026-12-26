import BanditRLProof.RL.OccupancyColumns
import BanditRLProof.RL.BoundedStepMean
import BanditRLProof.RL.ValueBellmanRank

/-!
Agarwal et al., June 27, 2026. Sufficient repair for Proposition 8.11, p. 102. A finite
state space and a common score cap give the V rank implication.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem state_occupancy_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype S] [MeasurableSingletonClass S]
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H d : ℕ)
    (Q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A) (B : ℝ),
    (∀ g, consistent H (Q g) (π g)) → (∀ g h, h < H → ∀ x, |Q g h x| ≤ B) →
    (∀ h < H, ∃ (β : F → EuclideanSpace ℝ (Fin d))
      (ψ : S → EuclideanSpace ℝ (Fin d)),
        representsLaw (fun f => stateLaw M μ (π f) h) β ψ) →
    vRank M μ H d Q π := by
  intro S A F _ _ _ _ _ M μ hp H d Q π B hc hb hocc
  refine ⟨hp,hc,?_,?_⟩
  · intro h hh f g
    exact (loss_integrable M H h hh (Q g) (π g) B (hc g) (hb g)).2 _
      (observation_probability M μ h (π f) (π g) (hc f).1 ((hc g).1 h))
  · intro h hh
    obtain ⟨β,ψ,hr⟩ := hocc h hh
    let ν := fun f => stateLaw M μ (π f) h
    let r := fun g s => stepMean M H h (Q g) (s,π g h s)
    have hp' (f) : IsProbabilityMeasure (ν f) := (occupancy_laws M μ (π f) (hc f).1 h).1
    have hu (g s) : |r g s| ≤ 2*B+1 :=
      bounded_step_mean M H h (Q g) (π g) B hh (hc g) (hb g) _
    obtain ⟨u,b,hf⟩ := (occupancy_columns ν β ψ r (2*B+1) hp' hr).2 hu
    exact ⟨u,_,b,_,hf⟩

end BanditRLProof.RL.BellmanRank
