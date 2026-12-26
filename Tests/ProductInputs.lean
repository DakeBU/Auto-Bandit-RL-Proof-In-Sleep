import BanditRLProof.RL.ProductInputs

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ProductInputsCanary

theorem countable_policy (M : Model Unit ℕ)
    (φ : Unit × ℕ → EuclideanSpace ℝ (Fin 2))
    (U : ℕ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (π : (Fin 1 → ↥(weights (fun s a => φ (s,a)) 1 (1:ℕ))) → ℕ → Unit → ℕ)
    (hf : ∀ y, ‖φ y‖ ≤ 1) (hb : boundedBackups M 1 φ 1 U)
    (hc : ∀ g, consistent 1 (productScore 1 φ 1 g) (π g)) :
    qRank M (Measure.dirac ()) 1 2 (productScore 1 φ 1) π := by
  obtain ⟨_,hb',hr⟩ := product_inputs M () 1 φ 1 U π zero_le_one
    (measurable_of_countable _) hf hb hc
  exact (budgeted_rank M () 1 2 1 (max 1 (2*1)) (productScore 1 φ 1) π (fun m p => qRadius 2 m 1 (1:ℕ) p) hc).1 hb' hr

theorem realizes_both (M : Model Unit Unit)
    (φ : Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (U : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hf : ∀ y, ‖φ y‖ ≤ 1) (hb : boundedBackups M 2 φ 0 U) :
    ∃ g, productScore 2 φ 0 g 0 = atStage M 2 0 ∧ productScore 2 φ 0 g 1 = atStage M 2 1 := by
  let π := fun (_ : Fin 2 → ↥(weights (fun s a => φ (s,a)) 0 (2:ℕ))) (_ : ℕ) (_ : Unit) => ()
  have hc : ∀ g, consistent 2 (productScore 2 φ 0 g) (π g) :=
    fun _ => ⟨fun _ => measurable_const,fun _ _ => ⟨measurable_of_finite _,fun _ _ => le_rfl⟩⟩
  obtain ⟨⟨g,hg⟩,_⟩ := product_inputs M () 2 φ 0 U π le_rfl (measurable_of_finite _) hf hb hc
  exact ⟨g,hg 0 (by decide),hg 1 (by decide)⟩

end Tests.ProductInputsCanary
