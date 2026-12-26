import BanditRLProof.RL.EliminationRun

/-!
Agarwal et al., June 27, 2026. Algorithm 8, p. 99. With a finite candidate class, measurable
choice fibers suffice for the joint accuracy tests.
-/

open MeasureTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Supplied draws with measurable choices, conditional product laws and optimization on nonempty feasible sets. -/
def finiteDraws {G Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure Ω) (H T m : ℕ) (ε : ℝ)
    (L : ℕ → G → Z → ℝ) (ν : ℕ → G → Measure Z)
    (u : G → ℝ) (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → Z) : Prop :=
  (∀ t < T, ∀ i, MeasurableSet {y | pick t y = i}) ∧
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) ∧
    ∀ᵐ ω ∂P, followsChoices H T ε u
      (fun t h g => batchMean (L h g) (D t h ω)) (fun t => pick t (past t ω))

theorem measurable_by_fibers {G Y : Type*} [MeasurableSpace Y] [Countable G]
    (f : Y → G) (hf : ∀ i, MeasurableSet {y | f y = i}) (a : G → ℝ) :
    Measurable (fun y => a (f y)) := by
  intro s _
  have he : (fun y => a (f y)) ⁻¹' s =
      ⋃ i : G, ⋃ (_ : a i ∈ s), {y | f y = i} := by
    ext y
    simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_setOf_eq]
    exact ⟨fun h => ⟨f y,h,rfl⟩,fun ⟨i,h,hi⟩ => hi.symm ▸ h⟩
  rw [he]
  exact MeasurableSet.iUnion fun i => MeasurableSet.iUnion fun _ => hf i

theorem finite_draws :
  ∀ {G Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y] [MeasurableSpace Z]
    [Fintype G] (P : Measure Ω) (H T m : ℕ) (δ ε : ℝ)
    (rate : ℕ → ℝ → ℝ) (L : ℕ → G → Z → ℝ) (ν : ℕ → G → Measure Z)
    (E : ℕ → G → G → ℝ) (u : G → ℝ) (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → Z),
    rate m (δ / (T * (H:ℝ))) ≤ ε → uniformRate H L rate → populationMeans H L ν E →
    finiteDraws P H T m ε L ν u past pick D →
      sampledRun P H T m δ ε rate L ν E u past pick D := by
  intro G Ω Y Z _ _ _ _ P H T m δ ε rate L ν E u past pick D hb hr hE h
  exact ⟨hb,hr,h.2.1,fun t ht j hj => batch_event m (L j) (fun y => E j (pick t y)) _
    (hE j hj).1 (fun g => measurable_by_fibers (pick t) (h.1 t ht) (fun i => E j i g)),h.2.2⟩

end BanditRLProof.RL.BellmanRank
