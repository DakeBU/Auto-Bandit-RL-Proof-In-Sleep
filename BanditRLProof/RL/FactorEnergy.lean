import BanditRLProof.RL.EuclideanFactors
import BanditRLProof.RL.LinUCBPotential

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 106. Expand the regularized norm in the
same Euclidean inner products as the rank factorization.
-/

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem factor_energy :
  ∀ {d : ℕ} (l : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (t : ℕ)
    (w : EuclideanSpace ℝ (Fin d)), 0 < l →
    let V := regularizedPrefixFeatureGram l (fun i => (x i).ofLp) t
    V.PosDef ∧ (matrixNorm V w)^2 = l * ‖w‖^2 + ∑ i ∈ Finset.range t, ⟪x i,w⟫^2 := by
  intro d l x t w hl V
  have hp : V.PosDef := regularizedPrefixFeatureGram_posDef l hl _ _
  refine ⟨hp,?_⟩
  rw [matrixNorm_sq V hp,dotProduct_mulVec_eq_quadraticForm]
  unfold V
  rw [regularizedPrefixFeatureGram_quadraticForm_eq_sum_sq,EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs,sq_abs]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [show ⟪x i,w⟫ = w.ofLp ⬝ᵥ star (x i).ofLp from
    EuclideanSpace.inner_eq_star_dotProduct (x i) w,star_trivial,dotProduct_comm]
  rfl

end BanditRLProof.RL.BellmanRank
