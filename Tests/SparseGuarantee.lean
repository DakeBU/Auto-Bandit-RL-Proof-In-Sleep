import BanditRLProof.RL.SparseGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.SparseGuaranteeCanary

theorem four_coordinates :
  ∀ {G S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Y]
    (Φ : Finset (Finset (Fin 4))) (U : ↥Φ → Set G)
    (M : Model S A) (x : S) (H d m : ℕ) (B C K W δ α : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (z : G)
    (hc : ∀ g, consistent H (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → (S × A) × S),
    0 < H → 0 < d → 0 ≤ K → 0 ≤ W → 0 < δ → δ < 1 → 0 < α →
    d ≤ 4 → Φ.Nonempty → (∀ i ∈ Φ, i.card = d) →
    (∀ g, ∃ i, g ∈ U i) → realizes M H (q z) →
    let L := weightedFamily M H q π
    let r := supportRadius K W (Fintype.card A) d
    (∀ i, uniformRate H (fun h (g : ↥(U i)) => L h g.val) r) →
    let ε := targetTolerance H d B C α
    let T := rankRounds H d B C ε
    supportBatch K W (Fintype.card A) d ε
      (d * Real.log (Real.exp 1 * (4:ℕ) / d) + Real.log (T*(H:ℝ)/δ)) ≤ m →
    let E := modeError true M x H q π
    budgeted H d B C E →
    let ν := fun h i => explorationLaw M (Measure.dirac x) h (π i)
    let b := r m (δ / (T * (H:ℝ)) / Fintype.card ↥Φ)
    (∀ t < T, ∀ h < H, freshBatch P (past t) (D t h) (fun y => ν h (pick t y))) →
    (∀ t < T, ∀ h < H, MeasurableSet (batchEvent m (L h) (fun y => E h (pick t y)) b)) →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    (∀ᵐ ω ∂P, followsChoices H T ε (fun g => predicted H (q g) 0 x) (e ω) (f ω)) →
    ∃ V : Set Ω, MeasurableSet V ∧ ENNReal.ofReal (1-δ) ≤ P V ∧
      ∀ ω ∈ V, recommendedValue M x H T q π hc (e ω) (f ω) α := by
  intro G S A Ω Y _ _ _ _ _ _ _
  exact sparse_guarantee 4

theorem six_supports (K W : ℝ) (A m : ℕ) (p : ℝ) :
    supportRadius K W A 2 m (p / Fintype.card ↥(BanditRLProof.RL.UniformLoss.choices 4 2)) =
      supportRadius K W A 2 m (p / 6) := by
  rw [Fintype.card_coe,(BanditRLProof.RL.UniformLoss.count_subsets
    4 2 (by decide) (by decide)).2.1]
  norm_num [Nat.choose]

end Tests.SparseGuaranteeCanary
