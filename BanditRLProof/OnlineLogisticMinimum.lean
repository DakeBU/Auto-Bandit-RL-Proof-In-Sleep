import BanditRLProof.OnlineLogisticSupport

/-!
Francesco Orabona, arXiv 1912.13213v10, printed p. 26, PDF p. 38.
The empirical risk is positive. A continuous nonnegative risk plus a positive quadratic term attains its minimum.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

theorem logistic_data [MeasurableSpace E] [BorelSpace E] {N : ℕ} [NeZero N]
    (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) :
    (∀ x, 0 < empirical (logisticLoss z y) x) ∧ Continuous (empirical (logisticLoss z y)) ∧
    Measurable (fun r : E × Fin N => logisticLoss z y r.1 r.2) ∧
    (∀ i, SubdifferentiableOn fullSpace (fun x => (logisticLoss z y x i : EReal))) ∧
    ∀ i x b, b ∈ SourceSubdifferential (fun v => (logisticLoss z y v i : EReal)) x → ‖b‖ ≤ R := by
  have supports (i : Fin N) (x : E) :
      ∃ b ∈ SourceSubdifferential (fun v => (logisticLoss z y v i : EReal)) x, ‖b‖ ≤ R := by
    have hv : ‖y i • z i‖ ≤ R := by
      rcases hy i with e | e <;> simpa [e] using hz i
    exact ⟨_, (logistic_support z y x i).1, (logistic_support z y x i).2.trans hv⟩
  refine ⟨?_, ?_, ?_, ?_, fun i => all_supports_bounded _ _ (supports i)⟩
  · intro x
    apply div_pos _ (Nat.cast_pos.mpr (NeZero.pos N))
    apply Finset.sum_pos (s := univ) _ univ_nonempty
    intro i _
    exact Real.log_pos (lt_add_of_pos_right _ (Real.exp_pos _))
  · unfold empirical logisticLoss
    fun_prop (disch := intros; positivity)
  · have my : Measurable y := Measurable.of_discrete
    have mz : Measurable z := Measurable.of_discrete
    unfold logisticLoss
    fun_prop
  · refine fun i => ⟨⟨fun _ => EReal.coe_ne_bot _, 0, logisticLoss z y 0 i, rfl⟩, ?_⟩
    intro x _
    obtain ⟨b, hb, _⟩ := supports i x
    exact ⟨b, hb⟩

theorem quadratic_minimum (F : E → ℝ) (hf : Continuous F) (hn : ∀ x, 0 ≤ F x)
    (c : ℝ) (hc : 0 < c) :
    ∃ v : E, ∀ u : E, F v + c * ‖v‖ ^ 2 ≤ F u + c * ‖u‖ ^ 2 := by
  let G := fun u : E => F u + c * ‖u‖ ^ 2
  let r := Real.sqrt (F 0 / c)
  have hr : 0 ≤ r := Real.sqrt_nonneg _
  have hzero : (0 : E) ∈ Metric.closedBall 0 r := Metric.mem_closedBall_self hr
  have hcont : Continuous G := by unfold G; fun_prop
  obtain ⟨v, _, hv⟩ := (isCompact_closedBall (0 : E) r).exists_isMinOn
    ⟨0, hzero⟩ hcont.continuousOn
  refine ⟨v, fun u => ?_⟩
  by_cases hu : u ∈ Metric.closedBall 0 r
  · exact hv hu
  · refine (hv hzero).trans ?_
    simp only [Metric.mem_closedBall, dist_zero_right, not_le] at hu
    have hsq : F 0 / c < ‖u‖ ^ 2 := by
      rw [← Real.sq_sqrt (div_nonneg (hn 0) hc.le)]
      exact pow_lt_pow_left₀ hu hr (by decide)
    have he := (div_lt_iff₀ hc).mp hsq
    simp only [G, norm_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, add_zero]
    nlinarith [hn u]

end BanditRL.OnlineTraining
