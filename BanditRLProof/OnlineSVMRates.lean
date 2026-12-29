import BanditRLProof.OnlinePenaltyRates

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and Theorem 3.1, pp. 24–26 and 38.
The unregularized labeled hinge has unit risk at zero. Prove continuity and nonnegativity and use the existing feature and label estimates to obtain both rates.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem hinge_zero {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) :
    empirical (labeledHinge z y) 0 = 1 := by
  have hp : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  simp [empirical,labeledHinge,sourceHinge,hp]

theorem hinge_floor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) (x : E) :
    0 ≤ empirical (labeledHinge z y) x := by
  apply div_nonneg _ (Nat.cast_nonneg N)
  refine sum_nonneg fun i _ => ?_
  simp only [labeledHinge,sourceHinge,EReal.toReal_coe]
  exact le_max_right _ _

theorem hinge_continuous {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) :
    Continuous (empirical (labeledHinge z y)) := by
  unfold empirical labeledHinge sourceHinge
  simp only [EReal.toReal_coe]
  fun_prop

theorem svm_rates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) :
    penaltyGuarantee μ R (labeledHinge z y) := by
  obtain ⟨_,hf,hs,hb⟩ := hinge_training_data z y hy R hz
  exact penalty_rates μ hm (labeledHinge z y) (hinge_continuous z y) (hinge_floor z y)
    (hinge_zero z y).le hf hs R hb

end BanditRL.OnlineTraining
