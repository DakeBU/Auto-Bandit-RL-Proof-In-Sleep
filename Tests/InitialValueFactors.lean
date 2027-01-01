import BanditRLProof.RL.InitialValueFactors

open MeasureTheory
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.InitialValueFactorsCanary

theorem one_direction :
    ∃ u : EuclideanSpace ℝ (Fin 1), ‖u‖ = 1 ∧
      factors (fun (_ _ : Unit) => (-2:ℝ)) (fun _ => u) (fun _ => (-2:ℝ) • u) 1 2 := by
  simpa using initial_value_factors (Measure.dirac ()) 1 1 2 (fun (_ _ : Unit) => -2)
    Nat.one_pos le_rfl (by norm_num) (fun _ => integrable_const _) (by norm_num)

theorem arbitrary_start (μ : Measure Bool) [IsProbabilityMeasure μ]
    (r : ℕ → Bool → ℝ) (hb : ∀ g s, |r g s| ≤ 1) :
    ∃ u : EuclideanSpace ℝ (Fin 3), ‖u‖ = 1 ∧
      factors (fun (_ : ℕ) g => ∫ s, r g s ∂μ)
        (fun _ => u) (fun g => (∫ s, r g s ∂μ) • u) 1 3 := by
  simpa using initial_value_factors μ 3 3 1 r (by decide) (by norm_num) le_rfl
    (fun _ => Integrable.of_finite) hb

end Tests.InitialValueFactorsCanary
