import BanditRLProof.RL.PlanningTransfer

/-!
Agarwal et al., June 27, 2026, p. 27. The true direction for Theorem 2.6.
-/

open MeasureTheory ProbabilityTheory Matrix Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [MeasurableSingletonClass S]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]

/-- Control the mean of a variable bounded in an interval. -/
theorem interval_mean (ν : Measure S) [IsProbabilityMeasure ν] (u : S → ℝ) {B : ℝ}
    (hu : ∀ s, u s ∈ Set.Icc 0 B) : (∫ s,u s ∂ν) ∈ Set.Icc 0 B := by
  refine ⟨integral_nonneg (fun s => (hu s).1),?_⟩
  simpa using integral_mono (table_integrable u ν) (integrable_const B) (fun s => (hu s).2)

/-- Bound the variance of squared deviations from a fixed center. -/
theorem square_fluctuation (u : S → ℝ) {B : ℝ}
    (hu : ∀ s, u s ∈ Set.Icc 0 B) (x : S × A) :
    rowVariance P (fun s => (u s)^2) x ≤ 4*B^2 * rowVariance P u x := by
  let m := ∫ s,u s ∂P x
  have hm := interval_mean (P x) u hu
  have h (s) : ((u s)^2-m^2)^2 ≤ 4*B^2 * (u s-m)^2 := by
    have a : (u s + m)^2 ≤ (2*B)^2 :=
      pow_le_pow_left₀ (add_nonneg (hu s).1 hm.1)
        (by linarith only [(hu s).2,hm.2]) _
    rw [sq_sub_sq,mul_pow]
    linarith only [mul_le_mul_of_nonneg_right a (sq_nonneg (u s-m))]
  have b := integral_mono (μ := P x) (table_integrable _ _) (table_integrable _ _) h
  rw [integral_const_mul,
    centered_second _ (fun s => (u s)^2) (table_integrable _ _) (table_integrable _ _) (m^2),
    centered_second _ u (table_integrable _ _) (table_integrable _ _) m] at b
  unfold rowVariance
  unfold m at b
  linarith only [b,sq_nonneg ((∫ s,(u s)^2 ∂P x) - (∫ s,u s ∂P x)^2)]
end

section
/-- Replace the true variance by the estimated variance in a fixed direction. -/
theorem replace_variance {V W B z : ℝ} (hv : 0 ≤ V) (hw : 0 ≤ W) (hb : 0 ≤ B)
    (hz : 0 ≤ z) (h : V-W ≤ 4*B*Real.sqrt (2*z)*Real.sqrt V + 2*B^2*z) :
    Real.sqrt (2*z)*Real.sqrt V + B*(2*z/3) ≤ Real.sqrt (32*W*z) + 16*B*z := by
  have a : V ≤ 2*W + 36*B^2*z := by
    have e := sq_nonneg (Real.sqrt V - 4*B*Real.sqrt (2*z))
    rw [sub_sq,Real.sq_sqrt hv,mul_pow,Real.sq_sqrt (by positivity)] at e
    linarith only [e,h]
  have b : Real.sqrt (2*z)*Real.sqrt V ≤ Real.sqrt (32*W*z) + 9*B*z := by
    rw [← Real.sqrt_mul (by positivity)]
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [add_sq,Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right a hz, mul_nonneg hw hz,
      show 0 ≤ 2*Real.sqrt (32*W*z)*(9*B*z) by positivity,sq_nonneg (B*z)]
  linarith only [b,mul_nonneg hb hz]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [MeasurableSingletonClass S]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]

/-- Combine two moment tests for a fixed bounded function. -/
theorem fixed_moments (u : S → ℝ) {B z : ℝ} (hb : 0 ≤ B) (hz : 0 ≤ z)
    (hu : ∀ s, u s ∈ Set.Icc 0 B) (x : S × A)
    (h : |rowShift P H u x| ≤
      Real.sqrt (2*z)*Real.sqrt (rowVariance P u x) + B*(2*z/3))
    (h₂ : |rowShift P H (fun s => (u s)^2) x| ≤
      Real.sqrt (2*z)*Real.sqrt (rowVariance P (fun s => (u s)^2) x) + B^2*(2*z/3)) :
    |rowShift P H u x| ≤ Real.sqrt (32*rowVariance H u x*z) + 16*B*z := by
  have hv : 0 ≤ rowVariance P u x := sub_nonneg.mpr (average_square (P x) u)
  have hw : 0 ≤ rowVariance H u x := sub_nonneg.mpr (average_square (H x) u)
  apply h.trans (replace_variance hv hw hb hz ?_)
  have hs : Real.sqrt (rowVariance P (fun s => (u s)^2) x) ≤
      2*B*Real.sqrt (rowVariance P u x) := by
    refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
    rw [mul_pow,Real.sq_sqrt hv]
    exact (square_fluctuation P u hu x).trans_eq (by ring)
  have b := (abs_le.mp h₂).2.trans (add_le_add
    (mul_le_mul_of_nonneg_left hs (Real.sqrt_nonneg _)) le_rfl)
  have h₁ := interval_mean (P x) u hu
  have h₃ := interval_mean (H x) u hu
  have k := mul_le_mul_of_nonneg_left (abs_le.mp h).1 (add_nonneg h₁.1 h₃.1)
  have l := mul_le_mul_of_nonneg_right
    (show (∫ s,u s ∂P x) + (∫ s,u s ∂H x) ≤ 2*B by linarith only [h₁.2,h₃.2])
    (show 0 ≤ Real.sqrt (2*z)*Real.sqrt (rowVariance P u x) + B*(2*z/3) by positivity)
  unfold rowShift at k b
  unfold rowVariance at k b l ⊢
  linarith only [k,b,l]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Check the true optimum in the empirical variance, allowing dependent rows. -/
theorem fixed_check_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let z := Real.log (4 * Fintype.card S * Fintype.card A / δ) / N
    directionalCheck P (sampledKernel X ω) γ z (topV P r γ) := by
  intro hs ha hx hi hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  let B := (1-γ)⁻¹
  let m : ℝ := 2 * Fintype.card S * Fintype.card A
  let L := Real.log (4 * Fintype.card S * Fintype.card A / δ)
  let z := L / N
  let v := topV P r γ
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have hz : 0 ≤ z := by unfold z; positivity
  have hb : 0 < B := inv_pos.mpr (sub_pos.mpr hlt)
  have hprob : m * Real.exp (-L) = δ/2 := by
    unfold L m
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
    norm_num
  obtain ⟨f,hf⟩ := optimal_rule P hr hγ hlt
  have hv (s) : v s ∈ Set.Icc 0 B := by
    unfold v
    rw [← hf,deterministic_consistency P f hr hγ hlt s]
    exact actionValue_bounds P _ hr hγ hlt _
  have hv' (s) : (v s)^2 ∈ Set.Icc 0 (B^2) :=
    ⟨sq_nonneg _,pow_le_pow_left₀ (hv s).1 (hv s).2 _⟩
  obtain ⟨E,me,pe,a⟩ := bernstein_rows μ P X hx hi hl v hb hL hv
  obtain ⟨F,mf,pf,b⟩ := bernstein_rows μ P X hx hi hl _ (pow_pos hb 2) hL hv'
  unfold m at hprob
  rw [hprob] at pe pf
  refine ⟨E ∩ F,me.inter mf,?_,?_⟩
  · linarith only [pe,pf,measureReal_union_add_inter (μ := μ) (s := E) mf,
      measureReal_le_one (μ := μ) (s := E ∪ F)]
  intro ω hw
  change directionalCheck P (sampledKernel X ω) γ z v
  intro x
  have h₁ := a ω hw.1 x
  have h₂ := b ω hw.2 x
  rw [show 2*L/N = 2*z by unfold z; ring,
    show 2*L/(3*N) = 2*z/3 by unfold z; ring] at h₁ h₂
  exact fixed_moments P (sampledKernel X ω) v hb.le hz hv x h₁ h₂
end

end BanditRLProof.DiscountedRL
