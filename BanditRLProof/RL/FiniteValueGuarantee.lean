import BanditRLProof.RL.FiniteSchedule
import BanditRLProof.RL.FiniteDraws
import BanditRLProof.RL.ValueGuarantee

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. V-mode policy accuracy at the
explicit sufficient batch size under uniform action sampling.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem finite_value_guarantee :
  ∀ {G S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] [Fintype G]
    [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Y]
    (M : Model S A) (s : S) (H d m : ℕ) (B C δ α : ℝ)
    (q : G → ℕ → S × A → ℝ) (π : G → ℕ → S → A) (z : G)
    (hc : ∀ g, consistent H (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (past : ℕ → Ω → Y) (pick : ℕ → Y → G)
    (D : ℕ → ℕ → Ω → Fin m → (S × A) × S),
    0 < H → 0 < d → 0 < δ → δ < 1 → 0 < α → realizes M H (q z) →
    (∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ)) →
    let ε := targetTolerance H d B C α
    let T := rankRounds H d B C ε
    sufficientBatch (3*Fintype.card A*H) (Fintype.card G) H T δ ε ≤ m →
    let E := modeError true M s H q π
    budgeted H d B C E →
    let L := weightedFamily M H q π
    let ν := fun h i => explorationLaw M (Measure.dirac s) h (π i)
    finiteDraws P H T m ε L ν (fun g => predicted H (q g) 0 s) past pick D →
    let f := fun (ω : Ω) t => pick t (past t ω)
    let e := fun (ω : Ω) t h g => batchMean (L h g) (D t h ω)
    ∃ U : Set Ω, MeasurableSet U ∧ ENNReal.ofReal (1-δ) ≤ P U ∧
      ∀ ω ∈ U, recommendedValue M s H T q π hc (e ω) (f ω) α := by
  intro G S A Ω Y _ _ _ _ _ _ _ _ M s H d m B C δ α q π z hc P _ past pick D
    hh hd hp hp' ha hz hq ε T hm E hf L ν hrun
  letI : Nonempty G := ⟨z⟩
  let rate := finiteRadius (3*Fintype.card A*H) (Fintype.card G)
  obtain ⟨he,_,hm',hr,hb⟩ := finite_schedule H d (Fintype.card G) m B C (3*Fintype.card A*H) δ α
    hh hd Fintype.card_pos hf.1 hf.2.1 (by positivity) hp hp' ha hm
  have hs := finite_draws P H T m δ ε rate L ν E (fun g => predicted H (q g) 0 s)
    past pick D hr (weighted_approximation M H q π hc hq)
    (sampling_modes M s H q π hc).2 hrun
  obtain ⟨U,hU,hpU,hu⟩ := value_guarantee M s H d m B C δ ε q π z hc P rate past pick D
    hh hd hm' hp hp' he hz hf hs
  refine ⟨U,hU,hpU,fun ω hω => ⟨(hu ω hω).1,?_⟩⟩
  exact fun t ht => ((hu ω hω).2 t ht).trans hb

end BanditRLProof.RL.BellmanRank
