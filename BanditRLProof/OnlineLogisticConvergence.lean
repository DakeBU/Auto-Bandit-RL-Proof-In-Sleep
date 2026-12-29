import BanditRLProof.OnlineLogisticSpecialCases

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1, Example 3.5 and Problem 3.1, pp. 24–26 and 33.
Problem 3.1. Bound the expected excess of the averaged training iterate using dataset-dependent constants chosen before every positive horizon and every legal policy. Prove convergence of expected risk for canonical feedback.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy

noncomputable section
namespace BanditRL.OnlineTraining

theorem problem_3_1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hr : 0 < R) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ ∀ T : ℕ, 0 < T → ∀ p : SupportPolicy (E := E),
      (∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p T) →
      0 ≤ trainedLogisticRisk z y R p T - sInf (Set.range (empirical (logisticLoss z y))) ∧
      trainedLogisticRisk z y R p T - sInf (Set.range (empirical (logisticLoss z y))) ≤
        (R / 2 + a + b * Real.log (T : ℝ)^2) / Real.sqrt (T : ℝ) := by
  obtain ⟨a,b,ha,hb,h⟩ := logistic_comparator z y R hr.le
  refine ⟨a,b,ha,hb,fun T ht p hp => ⟨sub_nonneg.mpr (risk_infimum z y R p T), ?_⟩⟩
  obtain ⟨v,hv,he⟩ := example_3_5 ht z y hy R hz hr p hp
  obtain ⟨x,hx⟩ := h T ht
  apply sub_le_iff_le_add.mpr
  refine (he.trans (add_le_add_right ((hv x).trans hx) _)).trans_eq ?_
  ring

theorem log_squared_over_root (a b : ℝ) :
    Tendsto (fun T : ℕ => (a + b * Real.log (T : ℝ)^2) / Real.sqrt (T : ℝ))
      atTop (𝓝 0) := by
  have ht : Tendsto (fun T : ℕ => (T : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have h : Tendsto (fun T : ℕ => Real.log (T : ℝ)^2 / Real.sqrt (T : ℝ)) atTop (𝓝 0) := by
    have l := (isLittleO_log_rpow_rpow_atTop 2
      (by norm_num : (0:ℝ) < 1/2)).tendsto_div_nhds_zero.comp ht
    simpa only [Function.comp_def, Real.sqrt_eq_rpow, Real.rpow_two] using l
  have c := (Real.tendsto_sqrt_atTop.comp ht).const_div_atTop a
  simpa only [Function.comp_def, add_div, mul_div_assoc, mul_zero, add_zero] using
    c.add (h.const_mul b)

theorem logistic_training_limit {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hr : 0 < R) :
    Tendsto (fun T => trainedLogisticRisk z y R canonicalPolicy T) atTop
      (𝓝 (sInf (Set.range (empirical (logisticLoss z y))))) := by
  obtain ⟨a,b,_,_,h⟩ := problem_3_1 z y hy R hz hr
  let m := sInf (Set.range (empirical (logisticLoss z y)))
  have l := (log_squared_over_root (R / 2 + a) b).add_const m
  rw [zero_add] at l
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds l
    (Eventually.of_forall fun _ => risk_infimum _ _ _ _ _) ?_
  filter_upwards [eventually_gt_atTop 0] with T ht
  exact sub_le_iff_le_add.mp (h T ht canonicalPolicy (logistic_feedback z y _ T)).2

end BanditRL.OnlineTraining
