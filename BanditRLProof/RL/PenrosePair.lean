import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–126.
Separate the residual in the data space from the invisible directions in the parameter space using both symmetric products.
-/

open Set
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def PenrosePair {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E →ₗ[ℝ] E) : Prop :=
  (∀ x, F (G (F x)) = F x) ∧
  (∀ y, G (F (G y)) = G y) ∧
  (∀ x y, inner ℝ (F (G x)) y = inner ℝ x (F (G y))) ∧
  (∀ x y, inner ℝ (G (F x)) y = inner ℝ x (G (F y)))

theorem penrose_residual {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E →ₗ[ℝ] E) (h : PenrosePair F G) (y z : E) :
    inner ℝ (y - F (G y)) (F z) = 0 := by
  rw [inner_sub_left, h.2.2.1 y (F z), h.1, sub_self]

theorem penrose_kernel {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (F G : E →ₗ[ℝ] E) (h : PenrosePair F G) (y z : E) (hz : F z = 0) :
    inner ℝ (G y) z = 0 := by
  have q := h.2.2.2 (G y) z
  rw [h.2.1, hz, map_zero, inner_zero_right] at q
  exact q

end BanditRLProof.PolicyGradient
