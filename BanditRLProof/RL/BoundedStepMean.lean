import BanditRLProof.RL.BoundedResiduals

/-!
Agarwal et al., June 27, 2026. Sufficient condition for the two occupancy statements on p. 102.
A uniform score bound controls all conditional residual means.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem bounded_step_mean :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (H h : ℕ) (q : ℕ → S × A → ℝ)
    (π : ℕ → S → A) (B : ℝ),
    h < H → consistent H q π → (∀ i < H, ∀ x, |q i x| ≤ B) →
    ∀ x, |stepMean M H h q x| ≤ 2*B+1 := by
  intro S A _ _ _ M H h q π B hh hc hb x
  have hu := (loss_integrable M H h hh q π B hc hb).1 x
  simpa [stepMean] using norm_integral_le_of_norm_le_const (μ := M.P h x)
    (f := residual M H h q x) (C := 2*B+1)
    (Filter.Eventually.of_forall fun y => (Real.norm_eq_abs _).trans_le (hu y))

end BanditRLProof.RL.BellmanRank
