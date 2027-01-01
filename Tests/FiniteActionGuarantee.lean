import BanditRLProof.RL.FiniteActionGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.FiniteActionGuaranteeCanary

theorem finite_unit_action_output {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (M : Model S A) (s : S) (q : Unit → ℕ → S × A → ℝ) (π : Unit → ℕ → S → A)
    (hc : ∀ g, consistent 1 (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (m : ℕ) (α : ℝ) (ha : 0 < α) (past : ℕ → Ω → Y)
    (D : ℕ → ℕ → Ω → Fin m → (S × A) × S) (hz : realizes M 1 (q ()))
    (hf : budgeted 1 1 1 1 (modeError false M s 1 q π))
    (hq : ∀ g h, h < 1 → ∀ x, |q g h x| ≤ (1:ℕ))
    (hm : sufficientBatch (3) (Fintype.card Unit) 1
      (rankRounds 1 1 1 1 (targetTolerance 1 1 1 1 α)) (1/2) (targetTolerance 1 1 1 1 α) ≤ m)
    (hr : finiteDraws P 1 (rankRounds 1 1 1 1 (targetTolerance 1 1 1 1 α)) m
      (targetTolerance 1 1 1 1 α) (scoreFamily M 1 q)
      (fun h g => observationLaw M (Measure.dirac s) h (π g) (π g))
      (fun g => predicted 1 (q g) 0 s) past (fun _ _ => ()) D) :
    envelope (atStage M 1 0) s - returnAt M 1 (π ()) (hc ()).1 0 s ≤ α := by
  obtain ⟨U,_,hp,hu⟩ := finite_action_guarantee M s 1 1 m 1 1 (1/2) α q π () hc P past
    (fun _ _ => ()) D Nat.one_pos Nat.one_pos (by norm_num) (by norm_num) ha hz hq (by simpa using hm) hf hr
  have hpos : 0 < P U := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1 - 1/2)).trans_le hp
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨⟨t,ht⟩,h⟩ := hu ω hω
  simpa using h t ht

theorem countable_actions (M : Model Unit ℕ) (q : Bool → ℕ → Unit × ℕ → ℝ)
    (π : Bool → ℕ → Unit → ℕ) (hc : ∀ g, consistent 4 (q g) (π g))
    (hq : ∀ g h, h < 4 → ∀ x, |q g h x| ≤ (4:ℕ)) :
    uniformRate 4 (scoreFamily M 4 q) (finiteRadius 12 2) := by
  have h := score_approximation M 4 q π hc hq
  norm_num at h
  exact h

end Tests.FiniteActionGuaranteeCanary
