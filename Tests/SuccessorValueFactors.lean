import BanditRLProof.RL.SuccessorValueFactors

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.SuccessorValueFactorsCanary

theorem weighted_sums (M : Model Bool Unit)
    (φ : ℕ → Bool × Unit → EuclideanSpace ℝ (Fin 2))
    (ψ : ℕ → Bool → EuclideanSpace ℝ (Fin 2)) (ht : normalizedTransitions M 1 φ ψ 3)
    (r : ℕ → Bool → ℝ) (hb : ∀ g s, |r g s| ≤ 2) (g : ℕ) :
    ‖∑ s, r g s • ψ 0 s‖ ≤ 6 := by
  have h := successor_value_factors M (Measure.dirac false) 1 0 φ ψ 3 2
    (fun _ _ _ => ()) r Nat.one_pos ht (fun _ _ => measurable_const) (by norm_num) hb
  convert h.2.2.2.1 g using 1
  norm_num

theorem constant_test (M : Model Unit Unit)
    (φ : ℕ → Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (ψ : ℕ → Unit → EuclideanSpace ℝ (Fin 1)) (ht : normalizedTransitions M 2 φ ψ 1) :
    let π := fun (_ : ℕ) (_ : Unit) => ()
    (∫ _s, (-1:ℝ) ∂stateLaw M (Measure.dirac ()) π 1) =
      ⟪∫ x, φ 0 x ∂pairLaw M (Measure.dirac ()) π 0,∑ s, (-1:ℝ) • ψ 0 s⟫ := by
  intro π
  exact (successor_value_factors M (Measure.dirac ()) 2 0 φ ψ 1 1 (fun _ : Unit => π)
    (fun _ _ => -1) (by decide) ht (fun _ _ => measurable_const) le_rfl
    (by norm_num)).2.2.2.2 () ()

end Tests.SuccessorValueFactorsCanary
