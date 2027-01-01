import BanditRLProof.RL.ValueGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ValueGuaranteeCanary

theorem unit_value_output {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Y]
    (M : Model S A) (s : S) (q : Unit → ℕ → S × A → ℝ) (π : Unit → ℕ → S → A)
    (hc : ∀ g, consistent 1 (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : ℕ → ℝ → ℝ) (past : ℕ → Ω → Y)
    (D : ℕ → ℕ → Ω → Fin 1 → (S × A) × S) (hz : realizes M 1 (q ()))
    (hf : budgeted 1 1 1 1 (modeError true M s 1 q π))
    (hr : sampledRun P 1 (rankRounds 1 1 1 1 1) 1 (1/2) 1 rate (weightedFamily M 1 q π)
      (fun h g => explorationLaw M (Measure.dirac s) h (π g))
      (modeError true M s 1 q π) (fun g => predicted 1 (q g) 0 s) past (fun _ _ => ()) D) :
    envelope (atStage M 1 0) s - returnAt M 1 (π ()) (hc ()).1 0 s ≤
      9 * Real.sqrt (rankLog 1 1 1 1 1) := by
  obtain ⟨U,_,hp,hu⟩ := value_guarantee M s 1 1 1 1 1 (1/2) 1 q π () hc P rate past
    (fun _ _ => ()) D Nat.one_pos Nat.one_pos Nat.one_pos (by norm_num) (by norm_num)
    zero_lt_one hz hf hr
  have hpos : 0 < P U := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1 - 1/2)).trans_le hp
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨⟨t,ht⟩,h⟩ := hu ω hω
  simpa using h t ht

theorem unit_action {S : Type*} [MeasurableSpace S] (M : Model S Unit)
    (q : Unit → ℕ → S × Unit → ℝ) (π : Unit → ℕ → S → Unit)
    (hc : consistent 1 (q ()) (π ())) (s y : S) :
    weightedFamily M 1 q π 0 () ((s,()),y) = scoreFamily M 1 q 0 () ((s,()),y) := by
  have h := (importance_formula M 1 0 Nat.one_pos (π ()) (q ()) hc).2 s () y
  simpa [weightedFamily,scoreFamily] using h

end Tests.ValueGuaranteeCanary
