import BanditRLProof.RL.RollInLaw
import BanditRLProof.RL.GreedyScores

/-!
Agarwal et al., June 27, 2026. Equations (8.1) and (8.2), pp. 96–97. The evaluated rule
and the roll-in rule can take different actions at the same state.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- One-step residual at a pair and realized successor state. -/
def residual {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H h : ℕ) (q : ℕ → S × A → ℝ) (x : S × A) (y : S) : ℝ :=
  q h x - M.r h x - predicted H q (h+1) y

/-- Integral of the one-step residual against the transition at a fixed pair. -/
def stepMean {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (H h : ℕ) (q : ℕ → S × A → ℝ) (x : S × A) : ℝ :=
  ∫ y, residual M H h q x y ∂M.P h x

/-- Average using roll-in states and the evaluated policy's action. -/
def vError {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (H h : ℕ)
    (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ) : ℝ :=
  ∫ s, stepMean M H h q (s,ρ h s) ∂stateLaw M μ π h

/-- Average under the full state and action law of the roll-in policy. -/
def qError {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (H h : ℕ)
    (π : ℕ → S → A) (q : ℕ → S × A → ℝ) : ℝ :=
  ∫ x, stepMean M H h q x ∂pairLaw M μ π h

theorem mean_measurable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] (M : Model S A) {H : ℕ} {q : ℕ → S × A → ℝ}
    {ρ : ℕ → S → A} (hc : consistent H q ρ) (h : ℕ) (hh : h < H) :
    Measurable (stepMean M H h q) := by
  have hm : Measurable (Function.uncurry (residual M H h q)) :=
    (((hc.2 h hh).1.sub (M.meas h)).comp measurable_fst).sub
      ((predicted_measurable hc (h+1)).comp measurable_snd)
  exact (hm.stronglyMeasurable.integral_kernel_prod_right (κ := M.P h)).measurable

theorem error_actions :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (μ : Measure S) (H h : ℕ), h < H →
    ∀ (π ρ : ℕ → S → A) (q : ℕ → S × A → ℝ),
    (∀ i, Measurable (π i)) → consistent H q ρ →
    (vError M μ H h π ρ q = ∫ s, (∫ y, predicted H q h s - M.r h (s,ρ h s) -
      predicted H q (h+1) y ∂M.P h (s,ρ h s)) ∂stateLaw M μ π h) ∧
    (qError M μ H h π q = ∫ s, stepMean M H h q (s,π h s) ∂stateLaw M μ π h) ∧
    qError M μ H h ρ q = vError M μ H h ρ ρ q := by
  intro S A _ _ _ M μ H h hh π ρ q hp hc
  have pair (σ : ℕ → S → A) (hs : Measurable (σ h)) :
      qError M μ H h σ q = ∫ s, stepMean M H h q (s,σ h s) ∂stateLaw M μ σ h :=
    integral_map (φ := fun s => (s,σ h s)) (measurable_id.prodMk hs).aemeasurable
      (mean_measurable M hc h hh).aestronglyMeasurable
  refine ⟨?_,pair π (hp h),pair ρ (hc.1 h)⟩
  simp only [vError,stepMean,residual,predicted_greedy hc h hh]

end BanditRLProof.RL.BellmanRank
