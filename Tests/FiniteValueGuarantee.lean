import BanditRLProof.RL.FiniteValueGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.FiniteValueGuaranteeCanary

theorem finite_unit_value_output {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSingletonClass A] [Fintype A] [MeasurableSpace Ω] [MeasurableSpace Y]
    (M : Model S A) (s : S) (q : Unit → ℕ → S × A → ℝ) (π : Unit → ℕ → S → A)
    (hc : ∀ g, consistent 1 (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (α : ℝ) (ha : 0 < α) (past : ℕ → Ω → Y)
    (D : ℕ → ℕ → Ω → Fin m → (S × A) × S) (hz : realizes M 1 (q ()))
    (hf : budgeted 1 1 1 1 (modeError true M s 1 q π))
    (hq : ∀ g h, h < 1 → ∀ x, |q g h x| ≤ (1:ℕ))
    (hm : sufficientBatch (3*Fintype.card A) (Fintype.card Unit) 1
      (rankRounds 1 1 1 1 (targetTolerance 1 1 1 1 α)) (1/2) (targetTolerance 1 1 1 1 α) ≤ m)
    (hr : finiteDraws P 1 (rankRounds 1 1 1 1 (targetTolerance 1 1 1 1 α)) m
      (targetTolerance 1 1 1 1 α) (weightedFamily M 1 q π)
      (fun h g => explorationLaw M (Measure.dirac s) h (π g))
      (fun g => predicted 1 (q g) 0 s) past (fun _ _ => ()) D) :
    envelope (atStage M 1 0) s - returnAt M 1 (π ()) (hc ()).1 0 s ≤ α := by
  obtain ⟨U,_,hp,hu⟩ := finite_value_guarantee M s 1 1 m 1 1 (1/2) α q π () hc P past
    (fun _ _ => ()) D Nat.one_pos Nat.one_pos (by norm_num) (by norm_num) ha hz hq (by simpa using hm) hf hr
  have hpos : 0 < P U := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1 - 1/2)).trans_le hp
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨⟨t,ht⟩,h⟩ := hu ω hω
  simpa using h t ht

theorem binary_threshold (n H T : ℕ) (δ ε : ℝ) :
    sufficientBatch (3 * Fintype.card Bool * H) n H T δ ε =
      sufficientBatch (6*H) n H T δ ε := by
  norm_num

end Tests.FiniteValueGuaranteeCanary
