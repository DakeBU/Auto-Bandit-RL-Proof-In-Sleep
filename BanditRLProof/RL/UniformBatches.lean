import BanditRLProof.RL.HistoryAccuracy
import BanditRLProof.RL.RoundUnion
import BanditRLProof.RL.AllocatedError
import BanditRLProof.RL.RealizedFeasibility

/-!
Agarwal et al., June 27, 2026. Lemma 8.14 and the conditional identity, pp. 104-105.
Obtain integrability, individual conditional means and one simultaneous event.
-/

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Measurable losses with probability sampling laws and the prescribed population identity whenever integrable. -/
def populationMeans {G Z : Type*} [MeasurableSpace Z] (H : ℕ)
    (L : ℕ → G → Z → ℝ) (ν : ℕ → G → Measure Z) (E : ℕ → G → G → ℝ) : Prop :=
  ∀ h < H, (∀ g, Measurable (L h g)) ∧
    ∀ i, IsProbabilityMeasure (ν h i) ∧
      ∀ g, Integrable (L h g) (ν h i) → (∫ z, L h g z ∂ν h i) = E h i g

theorem uniform_batches :
  ∀ {G Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    (P : Measure Ω) [IsProbabilityMeasure P] (H T m : ℕ) (δ : ℝ)
    (L : ℕ → G → Z → ℝ) (ν : ℕ → G → Measure Z) (E : ℕ → G → G → ℝ)
    (ε : ℕ → ℝ → ℝ) (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → Z),
    0 < H → 0 < T → 0 < m → 0 < δ → δ < 1 →
    uniformRate H L ε → populationMeans H L ν E →
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) →
    let b := ε m (δ / (T * (H:ℝ)))
    (∀ t < T, ∀ h < H, MeasurableSet (batchEvent m (L h) (fun y => E h (pick t y)) b)) →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    let U := {ω | accurate H T b (e ω) E (f ω)}
    (∀ t < T, ∀ h < H, ∀ g, Integrable (fun ω => e ω t h g) P ∧
      P[fun ω => e ω t h g | MeasurableSpace.comap (past t) ‹MeasurableSpace Y›] =ᵐ[P]
        fun ω => E h (f ω t) g) ∧
    MeasurableSet U ∧ ENNReal.ofReal (1-δ) ≤ P U := by
  intro G Ω Y Z _ _ _ P _ H T m δ L ν E ε past pick D hH hT hm hd hd' hr hv hf b hj f e U
  obtain ⟨hp,hp',_⟩ := allocated_radius 1 1 H T m δ hH hT hd hd'
  have hu := hr m _ hm hp hp'
  constructor
  · intro t ht h hh g
    obtain ⟨hl,ha⟩ := hv h hh
    have hi (ρ : Measure Z) [IsProbabilityMeasure ρ] : Integrable (L h g) ρ :=
      (hu h hh ρ).1 g
    obtain ⟨h1,h2⟩ := fresh_mean m P (past t) (D t h) (fun y => ν h (pick t y)) (L h g)
      hm (fun y => (ha (pick t y)).1) (hf t ht h hh) (hl g) hi
    refine ⟨h1,h2.trans (Filter.Eventually.of_forall fun ω => ?_)⟩
    haveI := (ha (f ω t)).1
    exact (ha (f ω t)).2 g (hi _)
  · let V := fun t h => {ω | ∀ g, |e ω t h g - E h (f ω t) g| ≤ b}
    apply round_union P H T δ V hH hT hd hd'
    intro t ht h hh
    have ha := (hv h hh).2
    refine history_accuracy m P (past t) (D t h) (fun y => ν h (pick t y))
      (L h) (fun y => E h (pick t y)) _ b (hf t ht h hh) ?_ ?_ (hj t ht h hh)
    · intro y
      haveI := (ha (pick t y)).1
      exact hu h hh _
    · intro y g
      haveI := (ha (pick t y)).1
      exact (ha (pick t y)).2 g ((hu h hh _).1 g)

end BanditRLProof.RL.BellmanRank
