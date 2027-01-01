import BanditRLProof.RL.ExplorationMeasure

/-!
Agarwal et al., June 27, 2026. Equation (8.3), p. 99. Apply the inverse propensity to the
signed residual and check measurability with the given greedy selector.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- The signed residual weighted by agreement with the evaluated action. -/
def importanceLoss {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Fintype A]
    (M : Model S A) (H h : ℕ) (ρ : ℕ → S → A) (q : ℕ → S × A → ℝ)
    (z : (S × A) × S) : ℝ :=
  (propensityWeight h ρ z).toReal * residual M H h q z.1 z.2

theorem residual_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) {H : ℕ} (h : ℕ) (hh : h < H)
    {ρ : ℕ → S → A} {q : ℕ → S × A → ℝ} (hc : consistent H q ρ) :
    Measurable (Function.uncurry (residual M H h q)) :=
  (((hc.2 h hh).1.sub (M.meas h)).comp measurable_fst).sub
    ((predicted_measurable hc (h+1)).comp measurable_snd)

theorem importance_formula :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] (M : Model S A) (H h : ℕ), h < H →
    ∀ (ρ : ℕ → S → A) (q : ℕ → S × A → ℝ), consistent H q ρ →
    Measurable (importanceLoss M H h ρ q) ∧
    ∀ (s : S) (a : A) (y : S),
    importanceLoss M H h ρ q ((s,a),y) =
      Set.indicator {ρ h s} (fun _ => (1:ℝ)) a / (1 / (Fintype.card A : ℝ)) *
        residual M H h q (s,a) y := by
  intro S A _ _ _ _ _ M H h hh ρ q hc
  refine ⟨(weight_measurable h ρ (hc.1 h)).ennreal_toReal.mul
    (residual_measurable M h hh hc),?_⟩
  intro s a y
  by_cases he : a = ρ h s <;>
    simp [importanceLoss,propensityWeight,matchMass,he]

end BanditRLProof.RL.BellmanRank
