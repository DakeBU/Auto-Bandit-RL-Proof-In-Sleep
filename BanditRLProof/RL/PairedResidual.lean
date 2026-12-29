import BanditRLProof.RL.PairedScores
import BanditRLProof.RL.SuccessorFeatures
import BanditRLProof.RL.AverageResidual

/-!
Agarwal et al., June 27, 2026. Proof correction for Proposition 8.9, p. 102. Subtract the
candidate-minus-optimal successor contribution in the conditional residual.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem paired_residual :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (ψ : S → EuclideanSpace ℝ (Fin d))
    (q : ℕ → S × A → ℝ) (θ w θ₀ w₀ : ℕ → EuclideanSpace ℝ (Fin d)),
    Measurable ψ → (∀ s, ‖ψ s‖ ≤ 1) →
    pairedScores H φ ψ q θ w → pairedScores H φ ψ (atStage M H) θ₀ w₀ →
    ∀ h < H, ∀ x,
      stepMean M H h q x = ⟪θ h - θ₀ h,φ x⟫ -
        ∫ s, ⟪valueVector H w (h+1) - valueVector H w₀ (h+1),ψ s⟫ ∂M.P h x := by
  intro S A _ _ _ d M H φ ψ q θ w θ₀ w₀ hm hb hq ho h hh x
  let u := valueVector H w (h+1)
  let v := valueVector H w₀ (h+1)
  have hj := paired_scores M H φ ψ q θ w θ₀ w₀ hq ho (h+1) hh
  have hnext : predicted H q (h+1) = fun s => ⟪u,ψ s⟫ :=
    funext fun s => (hj s).1
  have hopt : envelope (atStage M H (h+1)) = fun s => ⟪v,ψ s⟫ :=
    funext fun s => (hj s).2
  have hbell := (switch_seed M H).2.1 h hh x
  rw [(ho h hh).1,hopt] at hbell
  have hi := feature_integrable ψ hm hb (M.P h x)
  have hu : Integrable (fun s => ⟪u,ψ s⟫) (M.P h x) := hi.const_inner u
  have hv : Integrable (fun s => ⟪v,ψ s⟫) (M.P h x) := hi.const_inner v
  simp only [stepMean,residual,hnext,(hq h hh).1,inner_sub_left]
  rw [integral_sub (integrable_const (⟪θ h,φ x⟫ - M.r h x)) hu,
    integral_const,probReal_univ,one_smul,integral_sub hu hv]
  linarith only [hbell]

end BanditRLProof.RL.BellmanRank
