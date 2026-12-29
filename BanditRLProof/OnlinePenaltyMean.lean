import BanditRLProof.OnlineLogisticMinimum
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and the minimizer radius exercise, p. 38.
The common penalty enters exactly once after averaging a nonempty data set. At zero it vanishes. Nonnegative data risk gives a lower bound on the training objective.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

def penaltySample {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} (μ : ℝ) (f : E → Fin N → ℝ) (x : E) (i : Fin N) : ℝ :=
  μ / 2 * ‖x‖^2 + f x i

theorem penalty_mean {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) (x : E) :
    empirical (penaltySample μ f) x = μ / 2 * ‖x‖^2 + empirical f x := by
  have hp : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  simp only [empirical,penaltySample,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,add_div]
  rw [mul_div_cancel_left₀ _ hp]

theorem penalty_origin {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) :
    empirical (penaltySample μ f) 0 = empirical f 0 := by
  rw [penalty_mean]
  simp

theorem penalty_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (f : E → Fin N → ℝ)
    (hn : ∀ x, 0 ≤ empirical f x) (x : E) :
    μ / 2 * ‖x‖^2 ≤ empirical (penaltySample μ f) x := by
  rw [penalty_mean]
  apply (mul_le_mul_iff_right₀ hm).mp
  rw [mul_add]
  exact le_add_of_nonneg_right (mul_nonneg hm.le (hn x))

end BanditRL.OnlineTraining
