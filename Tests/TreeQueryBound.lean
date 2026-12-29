import BanditRLProof.RL.TreeQueryBound
open MeasureTheory ProbabilityTheory BanditRLProof.LowerBounds
noncomputable section
open BanditRLProof.LinearTree
namespace Tests.TreeQueryBoundCanary

theorem small_budget :
  ∀ {A : Type*} [DecidableEq A] [Fintype A] [MeasurableSpace A]
    [MeasurableSingletonClass A] [MeasurableSpace (PathState A)]
    [MeasurableSingletonClass (PathState A)]
    {d H : ℕ} [MeasurableSpace (LayerQuery A H)] [MeasurableSingletonClass (LayerQuery A H)]
    {X : Type*} [MeasurableSpace X] (ρ : ℝ) (v : A → Fin d → ℝ), separated ρ v →
    ∀ (D : SearchRule A (LayerQuery A H) (PathState A) X)
      (ν : Measure X) [IsProbabilityMeasure ν] (n m : ℕ), 0 < m → m ≤ H →
      20 ≤ Fintype.card A → 2^m ≤ Fintype.card A → 40*n*m < 2^m →
      ∃ k, (∫ x, recovery D nextReply (meanReply ρ v) k n x ∂ν) < 1/10 := by
  intro A _ _ _ _ _ _ d H _ _ X _ ρ v hv D ν _ n m hm hh hN hn hlt
  by_contra! hc
  exact hlt.not_ge (tree_budget ρ v hv D ν n m hm hh hN hn hc)

theorem concrete_budget (n : ℕ) (hn : n ≤ 100) : 40*n*16 < 2^16 := by
  omega

theorem visible_stop (k a : Fin 2) :
    let q : LayerQuery (Fin 2) 1 := ⟨(0,some ⟨[],List.nodup_nil⟩,a),⟨rfl,List.nodup_nil⟩⟩
    nextReply k q = none ↔ a = k := by
  intro q
  dsimp only [q]
  fin_cases k <;> fin_cases a <;> decide

theorem terminal_query (k : Fin 2) :
    let q : LayerQuery (Fin 2) 3 := ⟨(2,none,0),trivial⟩
    nextReply k q = none ∧ meanReply (1/6) testPair k q = 0 := by
  intro q
  simp [nextReply,pathNext,q,view,encode,treeNext,meanReply,adjustedMean,
    treeScore,BanditRLProof.FixedRegression.table,treeFeature]

end Tests.TreeQueryBoundCanary
