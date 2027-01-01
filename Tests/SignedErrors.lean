import BanditRLProof.RL.SignedErrors

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.SignedErrorsCanary

theorem empty_sum (M : Model Unit Unit) (q : ℕ → Unit × Unit → ℝ)
    (π : ℕ → Unit → Unit) (hc : consistent 0 q π) :
    predicted 0 q 0 () = returnAt M 0 π hc.1 0 () := by
  have h := (signed_errors M () 0 π q hc (by simp)).1
  simpa [sub_eq_zero] using h

theorem cancellation :
    ∃ (M : Model Unit Unit) (π : ℕ → Unit → Unit) (q : ℕ → Unit × Unit → ℝ)
      (hc : consistent 2 q π),
      qError M (Measure.dirac ()) 2 0 π q = -1 ∧
      qError M (Measure.dirac ()) 2 1 π q = 1 ∧
      predicted 2 q 0 () = returnAt M 2 π hc.1 0 () := by
  let M : Model Unit Unit :=
    { P := fun _ => Kernel.deterministic (fun _ => ()) measurable_const
      prob := fun _ => inferInstance
      r := fun _ _ => 0
      meas := fun _ => measurable_const
      bounds := fun _ _ => ⟨le_rfl,zero_le_one⟩ }
  let π := fun (_ : ℕ) (_ : Unit) => ()
  let q := fun (h : ℕ) (_ : Unit × Unit) => (h:ℝ)
  have hc : consistent 2 q π :=
    ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_const,fun _ _ => le_rfl⟩⟩
  let μ := Measure.dirac ()
  have hi (h : ℕ) (_ : h < 2) :
      Integrable (Function.uncurry (BanditRLProof.RL.BellmanRank.residual M 2 h q))
        (observationLaw M μ h π π) := by
    haveI := observation_probability M μ h π π hc.1 (hc.1 h)
    exact integrable_const (BanditRLProof.RL.BellmanRank.residual M 2 h q ((),()) ())
  have hr (h : ℕ) (hh : h < 2) :
      qError M μ 2 h π q = q h ((),()) - predicted 2 q (h+1) () := by
    haveI := observation_probability M μ h π π hc.1 (hc.1 h)
    rw [← (sample_errors M μ 2 h hh π π q hc.1 hc).2.2.2 (hi h hh)]
    change (∫ _z, (h:ℝ) - 0 - predicted 2 q (h+1) () ∂observationLaw M μ h π π) = _
    simp [q]
  have h0 : qError M μ 2 0 π q = -1 := by
    rw [hr 0 (by decide),predicted_greedy hc 1 (by decide)]
    simp [q]
  have h1 : qError M μ 2 1 π q = 1 := by
    rw [hr 1 (by decide)]
    simp [q,predicted]
  refine ⟨M,π,q,hc,h0,h1,sub_eq_zero.mp ?_⟩
  rw [(signed_errors M () 2 π q hc hi).1,Finset.sum_range_succ,Finset.sum_range_one,h0,h1]
  simp

end Tests.SignedErrorsCanary
