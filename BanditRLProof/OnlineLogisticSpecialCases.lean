import BanditRLProof.OnlineLogisticProtocol

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 3.1, Example 3.5 and Problem 3.1, pp. 24–26 and 33.
Evaluate the existing minimum in Example 3.5 at any comparator. Derive the rate at an attained optimum and an explicit absolute risk bound for a unit-margin separator.
-/

open MeasureTheory ProbabilityTheory Finset Filter Topology
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy

noncomputable section
namespace BanditRL.OnlineTraining

theorem logistic_competitor {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hr : 0 < R)
    (T : ℕ) (ht : 0 < T) (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p T) (u : E) :
    trainedLogisticRisk z y R p T ≤ empirical (logisticLoss z y) u +
      R * (1 + ‖u‖^2) / (2 * Real.sqrt (T : ℝ)) := by
  obtain ⟨v,hv,h⟩ := example_3_5 ht z y hy R hz hr p hp
  refine (h.trans (add_le_add_right (hv u) _)).trans_eq ?_
  ring

theorem attained_logistic_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hr : 0 < R)
    (T : ℕ) (ht : 0 < T) (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p T)
    (u : E) (hu : ∀ x, empirical (logisticLoss z y) u ≤ empirical (logisticLoss z y) x) :
    trainedLogisticRisk z y R p T - sInf (Set.range (empirical (logisticLoss z y))) ≤
      R * (1 + ‖u‖^2) / (2 * Real.sqrt (T : ℝ)) := by
  have m : IsLeast (Set.range (empirical (logisticLoss z y)))
      (empirical (logisticLoss z y) u) := by
    refine ⟨Set.mem_range_self _, ?_⟩
    rintro _ ⟨x,rfl⟩
    exact hu x
  rw [m.csInf_eq, sub_le_iff_le_add, add_comm]
  exact logistic_competitor z y hy R hz hr T ht p hp u

theorem unit_margin_loss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (w : E) (hw : ∀ i, 1 ≤ y i * inner ℝ (z i) w) (t : ℝ) (ht : 0 ≤ t) :
    empirical (logisticLoss z y) (t • w) ≤ Real.exp (-t) := by
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr (NeZero.pos N)
  have h (i) : logisticLoss z y (t • w) i ≤ Real.exp (-t) := by
    unfold logisticLoss
    rw [real_inner_smul_right]
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans ?_
    rw [add_sub_cancel_left]
    apply Real.exp_le_exp.mpr
    linarith only [le_mul_of_one_le_right ht (hw i)]
  apply (div_le_iff₀ hn).mpr
  refine (sum_le_sum (s := univ) (fun i _ => h i)).trans_eq ?_
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, mul_comm]

theorem separated_logistic_rate {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) (hr : 0 < R)
    (T : ℕ) (ht : 0 < T) (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => 1 / (R * Real.sqrt (T : ℝ)))
      (tapeLoss (logisticLoss z y) (fun _ => 1) ω) 0 p T)
    (w : E) (hw : ∀ i, 1 ≤ y i * inner ℝ (z i) w) :
    trainedLogisticRisk z y R p T ≤
      (1 + R / 2 + R / 8 * ‖w‖^2 * Real.log (T : ℝ)^2) / Real.sqrt (T : ℝ) := by
  have h1 : (1:ℝ) ≤ T := by exact_mod_cast ht
  have hT : (0:ℝ) < T := Nat.cast_pos.mpr ht
  have hs : 0 < Real.sqrt (T:ℝ) := by positivity
  have hl : 0 ≤ Real.log (Real.sqrt (T:ℝ)) := by
    rw [Real.log_sqrt hT.le]
    exact div_nonneg (Real.log_nonneg h1) (by norm_num)
  refine (logistic_competitor z y hy R hz hr T ht p hp
    (Real.log (Real.sqrt (T:ℝ)) • w)).trans ?_
  refine (add_le_add_left (unit_margin_loss z y w hw _ hl) _).trans_eq ?_
  rw [Real.exp_neg, Real.exp_log hs, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    Real.log_sqrt hT.le]
  ring

end BanditRL.OnlineTraining
