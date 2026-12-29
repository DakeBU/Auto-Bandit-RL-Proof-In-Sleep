import BanditRLProof.RL.GenerativeLSVI
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
Agarwal et al., June 27, 2026. Propositions 8.3 and 8.4, pp. 97–98. Integrate the
bounded features and connect the existing table to the Euclidean inner product.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem table_inner {S A : Type*} {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (u : EuclideanSpace ℝ (Fin d)) (x : S × A) :
    table (fun y => (φ y).ofLp) u.ofLp x = ⟪u,φ x⟫ := by
  rw [real_inner_comm]
  refine Eq.trans ?_ (EuclideanSpace.inner_eq_star_dotProduct (φ x) u).symm
  simp [table]

theorem feature_means :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (ν : Measure (S × A)) [IsProbabilityMeasure ν] (φ : S × A → EuclideanSpace ℝ (Fin d)),
    Measurable φ → (∀ x, ‖φ x‖ ≤ 1) →
    Integrable φ ν ∧ ‖∫ x, φ x ∂ν‖ ≤ 1 ∧
    ∀ u : EuclideanSpace ℝ (Fin d),
      (∫ x, table (fun y => (φ y).ofLp) u.ofLp x ∂ν) = ⟪∫ x, φ x ∂ν,u⟫ := by
  intro S A _ _ d ν _ φ hm hb
  have hi : Integrable φ ν :=
    Integrable.of_bound hm.aestronglyMeasurable 1 (Filter.Eventually.of_forall hb)
  refine ⟨hi,?_,?_⟩
  · simpa using norm_integral_le_of_norm_le_const (μ := ν) (f := φ)
      (C := 1) (Filter.Eventually.of_forall hb)
  · intro u
    simp only [table_inner]
    rw [integral_inner hi,real_inner_comm]

theorem table_size {S A : Type*} {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (hb : ∀ x, ‖φ x‖ ≤ 1)
    (u : EuclideanSpace ℝ (Fin d)) (x : S × A) :
    |table (fun y => (φ y).ofLp) u.ofLp x| ≤ ‖u‖ := by
  rw [table_inner]
  exact (abs_real_inner_le_norm u (φ x)).trans
    ((mul_le_mul_of_nonneg_left (hb x) (norm_nonneg u)).trans_eq (mul_one _))

end BanditRLProof.RL.BellmanRank
