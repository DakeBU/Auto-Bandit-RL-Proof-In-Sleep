import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Proposition 8.9, pp. 101 and 102. Join two equal-dimensional
feature blocks and control the resulting inner product and norm.
-/

open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Concatenation of Euclidean vectors of the same dimension. -/
def featureBlocks {d : ℕ} (u v : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin (d+d)) :=
  WithLp.toLp 2 (Fin.append u.ofLp v.ofLp)

theorem blocks_inner {d : ℕ} (x y u v : EuclideanSpace ℝ (Fin d)) :
    ⟪featureBlocks x y,featureBlocks u v⟫ = ⟪x,u⟫ + ⟪y,v⟫ := by
  change Fin.append u.ofLp v.ofLp ⬝ᵥ star (Fin.append x.ofLp y.ofLp) =
    u.ofLp ⬝ᵥ star x.ofLp + v.ofLp ⬝ᵥ star y.ofLp
  simp only [dotProduct,Fin.sum_univ_add,Pi.star_apply,Fin.append_left,Fin.append_right]

theorem feature_blocks :
  ∀ {d : ℕ} (x y u v : EuclideanSpace ℝ (Fin d)),
    ⟪featureBlocks x y,featureBlocks u v⟫ = ⟪x,u⟫ + ⟪y,v⟫ ∧
    ‖featureBlocks x y‖ ≤ ‖x‖ + ‖y‖ := by
  intro d x y u v
  refine ⟨blocks_inner x y u v,le_of_sq_le_sq ?_ (by positivity)⟩
  rw [← real_inner_self_eq_norm_sq,blocks_inner,real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq]
  nlinarith [mul_nonneg (norm_nonneg x) (norm_nonneg y)]

end BanditRLProof.RL.BellmanRank
