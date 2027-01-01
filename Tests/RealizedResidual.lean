import BanditRLProof.RL.RealizedResidual

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.RealizedResidualCanary

theorem last_step {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (q : ℕ → S × A → ℝ) (ρ : ℕ → S → A)
    (hc : consistent 1 q ρ) (he : realizes M 1 q) (x : S × A) :
    q 0 x = M.r 0 x := by
  have h := ((realized_errors M 0 1 0 Nat.one_pos ρ ρ q hc he).1 x).2
  simpa [stepMean,BanditRLProof.RL.BellmanRank.residual,predicted,sub_eq_zero] using h

theorem any_start {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) (s : S) (H : ℕ) (hH : 0 < H)
    (q : ℕ → S × A → ℝ) (π ρ : ℕ → S → A)
    (hc : consistent H q ρ) (he : realizes M H q) :
    vError M (Measure.dirac s) H 0 π ρ q = 0 ∧
      qError M (Measure.dirac s) H 0 π q = 0 :=
  (realized_errors M _ H 0 hH π ρ q hc he).2

end Tests.RealizedResidualCanary
