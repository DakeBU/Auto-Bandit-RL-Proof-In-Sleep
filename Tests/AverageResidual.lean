import BanditRLProof.RL.AverageResidual

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.AverageResidualCanary

theorem different_actions :
    ∃ (M : Model Unit Bool) (q : ℕ → Unit × Bool → ℝ) (π ρ : ℕ → Unit → Bool),
      consistent 1 q ρ ∧
      vError M (Measure.dirac ()) 1 0 π ρ q = 1 ∧
      qError M (Measure.dirac ()) 1 0 π q = 0 := by
  let M : Model Unit Bool :=
    { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
      prob := fun _ => inferInstance
      r := fun _ _ => 0
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨le_rfl,zero_le_one⟩ }
  let q := fun (_ : ℕ) (x : Unit × Bool) => if x.2 then (1:ℝ) else 0
  let π := fun (_ : ℕ) (_ : Unit) => false
  let ρ := fun (_ : ℕ) (_ : Unit) => true
  have hc : consistent 1 q ρ := by
    refine ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_of_finite _,?_⟩⟩
    intro s a
    cases a <;> norm_num [q,ρ]
  obtain ⟨_,hp,_⟩ := error_actions M (Measure.dirac ()) 1 0 Nat.one_pos π ρ q
    (fun _ => measurable_const) hc
  refine ⟨M,q,π,ρ,hc,?_,?_⟩
  · simp [vError,stateLaw,stepMean,BanditRLProof.RL.BellmanRank.residual,predicted,q,ρ,M]
  · rw [hp]
    simp [stateLaw,stepMean,BanditRLProof.RL.BellmanRank.residual,predicted,q,π,M]

theorem self_action {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (s : S) (q : ℕ → S × A → ℝ) (π : ℕ → S → A)
    (hc : consistent 1 q π) :
    vError M (Measure.dirac s) 1 0 π π q = qError M (Measure.dirac s) 1 0 π q :=
  (error_actions M _ _ _ Nat.one_pos π π q hc.1 hc).2.2.symm

end Tests.AverageResidualCanary
