import BanditRLProof.OnlineFairEntropy

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 54–55.
Use the tangent at the center and a chord near the endpoint to obtain a nonnegative gap on the right half.
-/

open BanditRLProof.KLUCB
noncomputable section
namespace BanditRL.OnlineBinomial

theorem quartic_margin_convex :
    ConvexOn ℝ (Set.Icc (1/2) quarticTurn) quarticMargin := by
  obtain ⟨ha, hb, he⟩ := quartic_turn_spec
  have inside : interior (Set.Icc (1/2) quarticTurn) ⊆ Set.Ioo (0:ℝ) 1 := by
    rw [interior_Icc]
    exact Set.Ioo_subset_Ioo (by norm_num) hb.le
  refine convexOn_of_hasDerivWithinAt2_nonneg (convex_Icc _ _)
    (f' := quarticSlope)
    (f'' := fun p => (p - 1/2)^2 * (53/10 - 186/5 * (p - 1/2)^2) / (p * (1-p)))
    (by unfold quarticMargin; fun_prop)
    (fun p hp => (quartic_margin_deriv p (inside hp)).hasDerivWithinAt)
    (fun p hp => (quartic_slope_deriv p (inside hp)).hasDerivWithinAt) ?_
  intro p hp
  have hden := mul_pos (inside hp).1 (sub_pos.mpr (inside hp).2)
  rw [interior_Icc] at hp
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr hp.1.le) (sub_nonneg.mpr ha.le)).2
    (by linarith only [hp.2])
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by linarith only [hsq, he])) hden.le

theorem quartic_margin_concave :
    ConcaveOn ℝ (Set.Icc quarticTurn 1) quarticMargin := by
  obtain ⟨ha, hb, he⟩ := quartic_turn_spec
  have inside : interior (Set.Icc quarticTurn 1) ⊆ Set.Ioo (0:ℝ) 1 := by
    rw [interior_Icc]
    exact Set.Ioo_subset_Ioo (by linarith) le_rfl
  refine concaveOn_of_hasDerivWithinAt2_nonpos (convex_Icc _ _)
    (f' := quarticSlope)
    (f'' := fun p => (p - 1/2)^2 * (53/10 - 186/5 * (p - 1/2)^2) / (p * (1-p)))
    (by unfold quarticMargin; fun_prop)
    (fun p hp => (quartic_margin_deriv p (inside hp)).hasDerivWithinAt)
    (fun p hp => (quartic_slope_deriv p (inside hp)).hasDerivWithinAt) ?_
  intro p hp
  have hden := mul_pos (inside hp).1 (sub_pos.mpr (inside hp).2)
  rw [interior_Icc] at hp
  have hsq := (sq_le_sq₀ (sub_nonneg.mpr ha.le) (sub_nonneg.mpr (ha.trans hp.1).le)).2
    (by linarith only [hp.1])
  exact div_nonpos_of_nonpos_of_nonneg
    (mul_nonpos_of_nonneg_of_nonpos (sq_nonneg _) (by linarith only [hsq, he])) hden.le

theorem quartic_margin_nonneg (p : ℝ) (hp : p ∈ Set.Icc (1/2:ℝ) 1) :
    0 ≤ quarticMargin p := by
  obtain ⟨ha, hb, _⟩ := quartic_turn_spec
  have zero : quarticMargin (1/2) = 0 := by
    simp [quarticMargin, one_div]
  have flat : quarticSlope (1/2) = 0 := by
    norm_num [quarticSlope]
  have left (y : ℝ) (hy : y ∈ Set.Icc (1/2) quarticTurn) : 0 ≤ quarticMargin y := by
    rcases hy.1.eq_or_lt with eq | lt
    · rw [← eq, zero]
    have s := quartic_margin_convex.le_slope_of_hasDerivAt
      ⟨le_rfl,ha.le⟩ hy lt (quartic_margin_deriv _ (by constructor <;> norm_num))
    rw [flat, slope_def_field, zero, sub_zero] at s
    simpa only [zero_mul] using (le_div_iff₀ (sub_pos.mpr lt)).mp s
  rcases le_total p quarticTurn with h | h
  · exact left p ⟨hp.1,h⟩
  have edge : 0 ≤ quarticMargin 1 := by
    rw [quarticMargin, Real.binEntropy_one]
    linarith only [Real.log_two_lt_d9]
  exact le_trans (le_min (left _ ⟨ha.le,le_rfl⟩) edge)
    (quartic_margin_concave.min_le_of_mem_Icc ⟨le_rfl,hb.le⟩ ⟨hb.le,le_rfl⟩ ⟨h,hp.2⟩)

end BanditRL.OnlineBinomial
