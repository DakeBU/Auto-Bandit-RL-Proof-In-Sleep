import BanditRLProof.RL.InitialValueFactors
import BanditRLProof.RL.SuccessorValueFactors
import BanditRLProof.RL.BoundedResiduals
import BanditRLProof.RL.ValueBellmanRank

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. Separate the conditional mean cap
from the score cap when deriving both V factor budgets.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- V rank with the additional choice of unit row budget and the specified common column budget. -/
def valueBudgets {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (H d : ℕ)
    (q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A) (C : ℝ) : Prop :=
  vRank M μ H d q π ∧
    ∀ h < H, ∃ X W : F → EuclideanSpace ℝ (Fin d),
      factors (fun f g => vError M μ H h (π f) (π g) (q g)) X W 1 C

theorem normalized_value_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [Fintype S] [MeasurableSingletonClass S] {d : ℕ}
    (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ] (H : ℕ)
    (φ : ℕ → S × A → EuclideanSpace ℝ (Fin d))
    (ψ : ℕ → S → EuclideanSpace ℝ (Fin d)) (B : ℝ)
    (q : F → ℕ → S × A → ℝ) (π : F → ℕ → S → A) (c : ℝ),
    normalizedTransitions M H φ ψ B → (∀ g, consistent H (q g) (π g)) →
    (∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ)) →
    1 ≤ c → (∀ g h, h < H → ∀ s, |stepMean M H h (q g) (s,π g h s)| ≤ c) →
    valueBudgets M μ H d q π (B*c) := by
  intro S A F _ _ _ _ _ d M μ hp H φ ψ B q π c ht hq hb hc hr
  haveI : Nonempty S := nonempty_of_isProbabilityMeasure μ
  have hf (h : ℕ) (hh : h < H) :
      ∃ X W : F → EuclideanSpace ℝ (Fin d),
        factors (fun f g => vError M μ H h (π f) (π g) (q g)) X W 1 (B*c) := by
    let r := fun g s => stepMean M H h (q g) (s,π g h s)
    have hm (g s) : |r g s| ≤ c := hr g h hh s
    cases h with
    | zero =>
      have hd := transition_dimension M H φ ψ B hh ht
      obtain ⟨u,_,hu⟩ := initial_value_factors μ d B c r hd ht.1 hc
        (fun _ => Integrable.of_finite) hm
      exact ⟨fun _ => u,_,hu⟩
    | succ i =>
      exact ⟨_,_,successor_value_factors M μ H i φ ψ B c π r (Nat.lt_of_succ_lt hh)
        ht (fun f => (hq f).1) hc hm⟩
  refine ⟨⟨hp,hq,?_,?_⟩,hf⟩
  · intro h hh f g
    exact (loss_integrable M H h hh (q g) (π g) H (hq g) (hb g)).2 _
      (observation_probability M μ h (π f) (π g) (hq f).1 ((hq g).1 h))
  · intro h hh
    obtain ⟨X,W,he⟩ := hf h hh
    exact ⟨X,W,1,B*c,he⟩

end BanditRLProof.RL.BellmanRank
