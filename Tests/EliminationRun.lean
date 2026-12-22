import BanditRLProof.RL.EliminationRun

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.EliminationRunCanary

theorem insufficient_tolerance {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure Ω) (ν : ℕ → Unit → Measure Z)
    (past : ℕ → Ω → Y) (D : ℕ → ℕ → Ω → Fin 1 → Z) :
    ¬ sampledRun P 1 1 1 (1/2) 1 (fun _ _ => 2) (fun _ _ _ => 0) ν (fun _ _ _ => 0)
      (fun _ => 0) past (fun _ _ => ()) D := by
  intro h
  exact (by norm_num : ¬ (2:ℝ) ≤ 1) h.1

theorem past_law {Ω Y Z : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    [MeasurableSpace Z] (P : Measure Ω) (ν : ℕ → Unit → Measure Z)
    (past : ℕ → Ω → Y) (D : ℕ → ℕ → Ω → Fin 1 → Z)
    (h : sampledRun P 1 1 1 (1/2) 1 (fun _ _ => 0) (fun _ _ _ => 0) ν (fun _ _ _ => 0)
      (fun _ => 0) past (fun _ _ => ()) D) : Measurable (D 0 0) := by
  obtain ⟨_,_,hp,_⟩ := h.2.2.1 0 Nat.one_pos 0 Nat.one_pos
  exact measurable_snd.comp hp.measurable

end Tests.EliminationRunCanary
