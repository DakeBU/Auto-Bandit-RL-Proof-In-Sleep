import BanditRLProof.RL.FactorCentering
import BanditRLProof.RL.ValueBellmanRank
import BanditRLProof.RL.ActionBellmanRank
import BanditRLProof.RL.RealizedResidual

/-!
Agarwal et al., June 27, 2026. Weight translation on p. 97. The perfect column permits
centering under either of the two independent rank hypotheses.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem realized_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) (H d : ℕ) (Q : F → ℕ → S × A → ℝ)
    (π : F → ℕ → S → A) (z : F), realizes M H (Q z) →
    (vRank M μ H d Q π →
      centeredBound H d (fun h f g => vError M μ H h (π f) (π g) (Q g)) z) ∧
    (qRank M μ H d Q π →
      centeredBound H d (fun h f g => qError M μ H h (π f) (Q g)) z) := by
  intro S A F _ _ _ M μ H d Q π z he
  constructor
  · rintro ⟨_,hc,_,hr⟩
    exact center_rank H d _ z hr fun h hh f =>
      (realized_errors M μ H h hh (π f) (π z) (Q z) (hc z) he).2.1
  · rintro ⟨_,hc,_,hr⟩
    exact center_rank H d _ z hr fun h hh f =>
      (realized_errors M μ H h hh (π f) (π z) (Q z) (hc z) he).2.2

end BanditRLProof.RL.BellmanRank
