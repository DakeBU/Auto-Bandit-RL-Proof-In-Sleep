import BanditRLProof.RL.ErrorObservations
import BanditRLProof.RL.EuclideanFactors

/-!
Agarwal et al., June 27, 2026. Definition 8.1, p. 96. Characterize V-Bellman rank via
integrable sample losses at the evaluated action and bounded Euclidean factors.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- V-Bellman rank bound for consistent scores and well-defined V expectations. -/
def vRank {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (μ : Measure S) (H d : ℕ) (Q : F → ℕ → S × A → ℝ)
    (π : F → ℕ → S → A) : Prop :=
  IsProbabilityMeasure μ ∧ (∀ f, consistent H (Q f) (π f)) ∧
    (∀ h < H, ∀ f g, Integrable (Function.uncurry (residual M H h (Q g)))
      (observationLaw M μ h (π f) (π g))) ∧
    rankBound H d (fun h f g => vError M μ H h (π f) (π g) (Q g))

theorem value_rank :
  ∀ {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] [Nonempty F]
    (M : Model S A) (μ : Measure S) (H d : ℕ) (Q : F → ℕ → S × A → ℝ)
    (π : F → ℕ → S → A),
    vRank M μ H d Q π ↔ IsProbabilityMeasure μ ∧ (∀ f, consistent H (Q f) (π f)) ∧
    ∀ h < H, ∃ (X W : F → EuclideanSpace ℝ (Fin d)) (B C : ℝ),
      1 ≤ B ∧ 1 ≤ C ∧ normBudget X B ∧ normBudget W C ∧
      ∀ f g, let ν := observationLaw M μ h (π f) (π g)
             let L := Function.uncurry (residual M H h (Q g))
             Integrable L ν ∧ (∫ z, L z ∂ν) = ⟪X f,W g⟫ := by
  intro S A F _ _ _ _ M μ H d Q π
  unfold vRank
  apply and_congr_right
  intro hp
  apply and_congr_right
  intro hc
  exact sample_factors H d
    (fun h f g => vError M μ H h (π f) (π g) (Q g))
    (fun h f g => observationLaw M μ h (π f) (π g))
    (fun h g => Function.uncurry (residual M H h (Q g)))
    (fun h hh f g => (sample_errors M μ H h hh (π f) (π g) (Q g) (hc f).1 (hc g)).2.2.1)

end BanditRLProof.RL.BellmanRank
