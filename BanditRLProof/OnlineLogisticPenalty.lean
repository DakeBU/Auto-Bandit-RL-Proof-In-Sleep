import BanditRLProof.OnlineSVMRates

/-!
Francesco Orabona, arXiv 1912.13213v10, Example 4.12 and Theorem 3.1, pp. 24–26 and 38.
The logistic risk at zero is log two. This fits the same projection ball and yields both regularized estimates.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)
noncomputable section
namespace BanditRL.OnlineTraining

theorem logistic_at_zero_parameter {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) :
    empirical (logisticLoss z y) 0 = Real.log 2 := by
  have hp : (N : ℝ) ≠ 0 := (Nat.cast_pos.mpr (NeZero.pos N)).ne'
  simp [empirical,logisticLoss,one_add_one_eq_two,mul_div_cancel_left₀ _ hp]

theorem logistic_zero_cap {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ) :
    empirical (logisticLoss z y) 0 ≤ 1 := by
  rw [logistic_at_zero_parameter]
  exact (Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)).trans (by norm_num)

theorem logistic_penalty_rates {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : ℝ) (hm : 0 < μ) {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) :
    penaltyGuarantee μ R (logisticLoss z y) := by
  obtain ⟨hn,hc,hf,hs,hb⟩ := logistic_data z y hy R hz
  exact penalty_rates μ hm (logisticLoss z y) hc (fun x => (hn x).le)
    (logistic_zero_cap z y) hf hs R hb

end BanditRL.OnlineTraining
