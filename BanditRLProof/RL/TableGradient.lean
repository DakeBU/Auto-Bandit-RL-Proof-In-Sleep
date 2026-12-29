import BanditRLProof.RL.LogitReturn
import BanditRLProof.RL.PlanningDual
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Establish the table pairing from an actual derivative by testing every coordinate.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

def tableGradient {S A : Type*} [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (θ : S → A → ℝ) : S → A → ℝ :=
  fun s a => deriv (fun t : ℝ => J (θ + t • logitUnit s a)) 0

theorem table_expansion {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A] (v : S → A → ℝ) :
    ∑ s, ∑ a, v s a • logitUnit s a = v := by
  funext u b
  simp [sum_apply, logitUnit, Pi.smul_apply, mul_ite]

theorem coordinate_differential {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (θ : S → A → ℝ) (L : (S → A → ℝ) →L[ℝ] ℝ) (hL : HasFDerivAt J L θ)
    (s : S) (a : A) :
    tableGradient J θ s a = L (logitUnit s a) := by
  let l := fun t : ℝ => θ + t • logitUnit s a
  have hl : HasDerivAt l (logitUnit s a) 0 := by
    simpa only [one_smul] using
      ((hasDerivAt_id' (0:ℝ)).smul_const (logitUnit s a)).const_add θ
  have hd : HasFDerivAt J L (l 0) := by simpa [l] using hL
  exact (hd.comp_hasDerivAt 0 hl).deriv

theorem table_pairing {S A : Type*} [Fintype S] [Fintype A] [DecidableEq S] [DecidableEq A]
    (J : (S → A → ℝ) → ℝ) (θ : S → A → ℝ) (L : (S → A → ℝ) →L[ℝ] ℝ) (hL : HasFDerivAt J L θ)
    (v : S → A → ℝ) :
    L v = ∑ s, ∑ a, tableGradient J θ s a * v s a := by
  calc
    L v = L (∑ s, ∑ a, v s a • logitUnit s a) := congrArg L (table_expansion v).symm
    _ = _ := by
      simp only [map_sum, map_smul, smul_eq_mul, coordinate_differential J θ L hL, mul_comm]

end BanditRLProof.PolicyGradient
