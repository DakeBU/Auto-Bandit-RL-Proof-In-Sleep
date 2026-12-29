import BanditRLProof.RL.UniformApproximation
import BanditRLProof.RL.SimultaneousEvent

/-!
Agarwal et al., June 27, 2026. Corollary 8.13 and Lemma A.20, pp. 104, 198–199. Any finite
cover by classes with a shared uniform rate gives the divided-confidence rate.
-/

open MeasureTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem covered_rate :
  ∀ {G I Z : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Z]
    (H : ℕ) (L : ℕ → G → Z → ℝ) (C : I → Set G) (rate : ℕ → ℝ → ℝ),
    (∀ g, ∃ i, g ∈ C i) →
    (∀ i, uniformRate H (fun h (g : ↥(C i)) => L h g.val) rate) →
    uniformRate H L (fun m p => rate m (p / Fintype.card I)) := by
  intro G I Z _ _ _ H L C rate hc hr m p hm hp hp' h hh ν hν
  let P := Measure.pi (fun _ : Fin m => ν)
  let b := rate m (p / Fintype.card I)
  let good := fun i (D : Fin m → Z) => ∀ g : ↥(C i),
    |batchMean (L h g.val) D - ∫ z, L h g.val z ∂ν| ≤ b
  refine ⟨?_,?_⟩
  · intro g
    obtain ⟨i,hi⟩ := hc g
    exact (hr i m p hm hp hp' h hh ν).1 ⟨g,hi⟩
  · haveI : IsProbabilityMeasure P := by unfold P; infer_instance
    obtain ⟨E,he,hmass,hgood⟩ := UniformLoss.simultaneous P p good hp hp'
      (fun i q hq hq' eq => by
        subst q
        exact (hr i m _ hm hq hq' h hh ν).2)
    refine ⟨E,he,hmass,?_⟩
    intro D hD g
    obtain ⟨i,hi⟩ := hc g
    exact hgood D hD i ⟨g,hi⟩

end BanditRLProof.RL.BellmanRank
