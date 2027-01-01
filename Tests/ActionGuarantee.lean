import BanditRLProof.RL.ActionGuarantee

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ActionGuaranteeCanary

theorem unit_action_output {S A Ω Y : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    [MeasurableSpace Ω] [MeasurableSpace Y]
    (M : Model S A) (s : S) (q : Unit → ℕ → S × A → ℝ) (π : Unit → ℕ → S → A)
    (hc : ∀ g, consistent 1 (q g) (π g)) (P : Measure Ω) [IsProbabilityMeasure P]
    (rate : ℕ → ℝ → ℝ) (past : ℕ → Ω → Y)
    (D : ℕ → ℕ → Ω → Fin 1 → (S × A) × S) (hz : realizes M 1 (q ()))
    (hf : budgeted 1 1 1 1 (modeError false M s 1 q π))
    (hr : sampledRun P 1 (rankRounds 1 1 1 1 1) 1 (1/2) 1 rate (scoreFamily M 1 q)
      (fun h g => observationLaw M (Measure.dirac s) h (π g) (π g))
      (modeError false M s 1 q π) (fun g => predicted 1 (q g) 0 s) past (fun _ _ => ()) D) :
    envelope (atStage M 1 0) s - returnAt M 1 (π ()) (hc ()).1 0 s ≤
      9 * Real.sqrt (rankLog 1 1 1 1 1) := by
  obtain ⟨U,_,hp,hu⟩ := action_guarantee M s 1 1 1 1 1 (1/2) 1 q π () hc P rate past
    (fun _ _ => ()) D Nat.one_pos Nat.one_pos Nat.one_pos (by norm_num) (by norm_num)
    zero_lt_one hz hf hr
  have hpos : 0 < P U := (ENNReal.ofReal_pos.mpr (by norm_num : (0:ℝ) < 1 - 1/2)).trans_le hp
  obtain ⟨ω,hω⟩ := nonempty_of_measure_ne_zero hpos.ne'
  obtain ⟨⟨t,ht⟩,h⟩ := hu ω hω
  simpa using h t ht

theorem empirical_tie (e : ℕ → ℕ → Unit → ℝ)
    (h : e 0 0 () = -e 1 0 ()) :
    selfEstimate 1 e (fun _ => ()) 0 = selfEstimate 1 e (fun _ => ()) 1 := by
  simp [selfEstimate,h]

end Tests.ActionGuaranteeCanary
