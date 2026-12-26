import BanditRLProof.RL.ProductRealization
import BanditRLProof.RL.CompleteApproximation
import BanditRLProof.RL.BudgetedRank

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
One full product class supplies realization, uniform budgets and
statistical accuracy simultaneously.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem product_inputs :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (x : S) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W : ℝ)
    (U : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (π : (Fin H → ↥(weights (fun s a => φ (s,a)) W H)) → ℕ → S → A),
    0 ≤ W → Measurable φ → (∀ y, ‖φ y‖ ≤ 1) → boundedBackups M H φ W U →
    let q := productScore H φ W
    (∀ g, consistent H (q g) (π g)) →
    (∃ z, realizes M H (q z)) ∧
    budgeted H d 1 (max 1 (2*W)) (modeError false M x H q π) ∧
    uniformRate H (scoreFamily M H q) (fun m p => qRadius d m W H p) := by
  intro S A _ _ _ d M x H φ W U π hw hm hf hb q hc
  obtain ⟨hz,h0,hu,hs⟩ := product_realization M H φ W U hw hb
  obtain ⟨_,hr,ha⟩ := complete_approximation M (Measure.dirac x) H d φ W U
    (productWeight H φ W) π hw hm hf hb h0 hu hs hc
  refine ⟨hz,⟨le_rfl,le_max_left _ _,?_⟩,hr⟩
  intro h hh
  exact ⟨_,_,ha h hh⟩

end BanditRLProof.RL.BellmanRank
