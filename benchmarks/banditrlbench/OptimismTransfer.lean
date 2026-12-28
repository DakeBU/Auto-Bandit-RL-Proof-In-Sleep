import BanditRLProof.Algorithms.UCB
import BanditRLProof.OFULFiniteActionOptimism

/- Two reconstructions of one deterministic transfer. This file is outside the
   production library and is never part of the agent's import surface. -/
namespace BenchTransfer

open BanditRLProof
open scoped MatrixOrder

theorem comparison {x y u v w τ : ℝ}
    (lo : x ≤ u) (maximize : u ≤ v + τ) (hi : v ≤ y + w) :
    x - y ≤ w + τ := by
  linarith

theorem scalar {Arm : Type} (μ m r : Arm → ℝ) (b a : Arm) (τ : ℝ)
    (upper : μ b ≤ UCB.confidenceScore m r b)
    (lower : m a - r a ≤ μ a)
    (choice : UCB.confidenceScore m r b ≤ UCB.confidenceScore m r a + τ) :
    UCB.meanGap μ b a ≤ 2 * r a + τ := by
  apply comparison upper choice
  unfold UCB.confidenceScore
  linarith

theorem linear {F : Type} [Fintype F] [DecidableEq F]
    (V : Matrix F F ℝ) (pd : V.PosDef) (estimate truth x y : F → ℝ)
    (β τ : ℝ) (ellipsoid : OFUL.matrixNorm V (estimate - truth) ≤ β)
    (choice : OFUL.optimisticScore estimate V β x ≤
      OFUL.optimisticScore estimate V β y + τ) :
    OFUL.linearValue truth x - OFUL.linearValue truth y ≤
      2 * β * OFUL.confidenceWidth V y + τ := by
  have upper := OFUL.linearValue_le_optimisticScore_of_matrixNorm_sub_le
    V pd estimate truth β x ellipsoid
  have lower := OFUL.optimisticScore_le_linearValue_add_two_mul_bonus_of_matrixNorm_sub_le
    V pd estimate truth β y ellipsoid
  fail_if_success solve_by_elim only [comparison, lower, upper]
  solve_by_elim only [lower, choice, comparison, upper]

theorem toleranceNecessary (c : ℝ) (hc : c < 1) :
    ∃ x y u v w τ : ℝ, 0 ≤ τ ∧ x ≤ u ∧ u ≤ v + τ ∧ v ≤ y + w ∧
      w + c * τ < x - y := by
  exact ⟨1, 0, 1, 0, 0, 1, by norm_num, le_rfl, by norm_num, by norm_num, by simpa using hc⟩

#print axioms comparison
#print axioms scalar
#print axioms linear
#print axioms toleranceNecessary
end BenchTransfer
