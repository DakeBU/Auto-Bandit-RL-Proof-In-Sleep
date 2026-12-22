import BanditRLProof.RL.EliminationRun

/-!
Agarwal et al., June 27, 2026. Theorem 8.6 in V mode, p. 100. Apply the probability bound
to the importance-weighted loss from an independent uniform current action.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem value_guarantee :
  ∀ {G S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Y]
    (M : Model S A) (s : S) (H d m : ℕ) (B C δ ε : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (z : G)
    (hc : ∀ g, consistent H (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : ℕ → ℝ → ℝ) (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → (S × A) × S),
    0 < H → 0 < d → 0 < m → 0 < δ → δ < 1 → 0 < ε → realizes M H (q z) →
    let T := rankRounds H d B C ε
    let E := modeError true M s H q π
    budgeted H d B C E →
    let L := weightedFamily M H q π
    let ν := fun h i => explorationLaw M (Measure.dirac s) h (π i)
    sampledRun P H T m δ ε rate L ν E (fun g => predicted H (q g) 0 s) past pick D →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    ∃ U : Set Ω, MeasurableSet U ∧ ENNReal.ofReal (1-δ) ≤ P U ∧
      ∀ ω ∈ U, recommendedValue M s H T q π hc (e ω) (f ω)
        (9 * (ε * Real.sqrt ((d:ℝ) * (H:ℝ)^3 * rankLog H d B C ε))) := by
  intro G S A Ω Y _ _ _ _ _ _ _ M s H d m B C δ ε q π z hc P _ rate past pick D
    hh hd hm hp hp' he hz T E hf L ν hrun
  have hr := (budgeted_rank M s H d B C q π rate hc).2 hf hrun.2.1
  exact elimination_run true M s H d m B C δ ε q π z hc P rate past pick L ν D
    hh hd hm hp hp' he hz hf hr (sampling_modes M s H q π hc).2 hrun

end BanditRLProof.RL.BellmanRank
