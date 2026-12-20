import BanditRLProof.RL.HistoryPolicy

/-!
Section 1.2 of Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning:
Theory and Algorithms, June 27, 2026, pp. 9–10. Infinite actions may prevent
the maxima in (1.6) and (1.7) from existing. Use two decision times and a
singleton state that never changes. Only the second action earns a reward.
Both integrals range over arbitrary randomized history policies.
-/

open MeasureTheory BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.FiniteHorizonRL.TwoRounds

def payoff (a : ℕ) : ℝ := 1 - ((a : ℝ) + 1)⁻¹

/-- Retain the prescribed first action, including a first action off the support. -/
def afterFirst (π : Policy Unit ℕ) (a : ℕ) : ℝ :=
  ∫ b, payoff b ∂(π [((),a)] () : Measure ℕ)

/-- Sample both actions and let the second action depend on the first. -/
def total (π : Policy Unit ℕ) : ℝ :=
  ∫ a, afterFirst π a ∂(π [] () : Measure ℕ)

/-- A strictly positive shortfall stays strictly positive in expectation. -/
theorem mean {g : ℕ → ℝ} (h : ∀ n, 0 ≤ g n ∧ g n < 1)
    (μ : Measure ℕ) [IsProbabilityMeasure μ] :
    0 ≤ (∫ n, g n ∂μ) ∧ (∫ n, g n ∂μ) < 1 := by
  have hi : Integrable g μ := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1
    filter_upwards with n
    rw [Real.norm_of_nonneg (h n).1]
    exact (h n).2.le
  refine ⟨integral_nonneg fun n => (h n).1,?_⟩
  have pos (n) : 0 < 1 - g n := sub_pos.mpr (h n).2
  have univ : Function.support (fun n => 1 - g n) = Set.univ :=
    Set.eq_univ_of_forall fun n => (pos n).ne'
  have hs : 0 < ∫ n, 1 - g n ∂μ := by
    rw [integral_pos_iff_support_of_nonneg (fun n => (pos n).le)
      ((integrable_const (1:ℝ)).sub hi),univ,measure_univ]
    exact zero_lt_one
  rw [integral_sub (integrable_const _) hi] at hs
  simpa using sub_pos.mp hs

private theorem payoff_range (a : ℕ) : 0 ≤ payoff a ∧ payoff a < 1 := by
  unfold payoff
  exact ⟨sub_nonneg.mpr (inv_le_one_of_one_le₀ (by simp)), sub_lt_self _ (by positivity)⟩

private def repeatAction (n : ℕ) : Policy Unit ℕ :=
  fun _ _ => ⟨Measure.dirac n,inferInstance⟩

theorem exact_sup {I : Type*} [Nonempty I] (g : I → ℝ) (h : ∀ i, g i < 1)
    (hit : ∀ n, ∃ i, g i = payoff n) : (⨆ i, g i) = 1 := by
  have hb : BddAbove (Set.range g) := ⟨1,by rintro _ ⟨i,rfl⟩; exact (h i).le⟩
  refine le_antisymm (ciSup_le fun i => (h i).le) ?_
  by_contra! hh
  obtain ⟨n,hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hh)
  obtain ⟨i,hi⟩ := hit n
  rw [one_div] at hn
  have hw := le_ciSup hb i
  rw [hi,payoff] at hw
  linarith

/-- Supremum values exist. Neither an action maximizing the last reward nor
a policy maximizing the two-stage return exists. The conditional assertion
about an existing greedy selector is unaffected. -/
theorem nonattainment :
  (∀ a, payoff a ∈ Set.Icc (0 : ℝ) 1) ∧
  (∀ a, payoff a < payoff (a+1)) ∧
  (⨆ a, payoff a) = 1 ∧
  (∀ π a, afterFirst π a < 1) ∧
  (∀ a, (⨆ π, afterFirst π a) = 1) ∧
  (∀ π, total π < 1) ∧
  (⨆ π, total π) = 1 ∧
  (¬ ∃ a, ∀ b, payoff b ≤ payoff a) ∧
  (¬ ∃ π, ∀ ρ, total ρ ≤ total π) := by
  letI : Nonempty (Policy Unit ℕ) := ⟨repeatAction 0⟩
  have hs (a : ℕ) : payoff a < payoff (a+1) := by
    unfold payoff
    apply sub_lt_sub_left
    rw [← one_div,← one_div]
    exact one_div_lt_one_div_of_lt (by positivity) (by push_cast; linarith)
  have hc (π : Policy Unit ℕ) (a : ℕ) : 0 ≤ afterFirst π a ∧ afterFirst π a < 1 :=
    mean payoff_range (π [((),a)] () : Measure ℕ)
  have hj (π : Policy Unit ℕ) : total π < 1 :=
    (mean (hc π) (π [] () : Measure ℕ)).2
  have ha (n a : ℕ) : afterFirst (repeatAction n) a = payoff n := by
    change (∫ b, payoff b ∂Measure.dirac n) = _
    rw [integral_dirac]
  have htotal : (⨆ π, total π) = 1 := by
    apply exact_sup total hj
    intro n
    refine ⟨repeatAction n,?_⟩
    change (∫ a, afterFirst (repeatAction n) a ∂Measure.dirac n) = _
    rw [integral_dirac,ha]
  refine ⟨fun a => ⟨(payoff_range a).1,(payoff_range a).2.le⟩,hs,
    exact_sup payoff (fun n => (payoff_range n).2) (fun n => ⟨n,rfl⟩),
    fun π a => (hc π a).2,fun a => exact_sup (fun π => afterFirst π a)
      (fun π => (hc π a).2) (fun n => ⟨repeatAction n,ha n a⟩),hj,htotal,?_,?_⟩
  · rintro ⟨a,h⟩
    exact (hs a).not_ge (h (a+1))
  · rintro ⟨π,h⟩
    exact (hj π).not_ge (htotal.symm.trans_le (ciSup_le h))

end BanditRLProof.FiniteHorizonRL.TwoRounds
