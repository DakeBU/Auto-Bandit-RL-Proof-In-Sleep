import BanditRLProof.RL.ComponentBounds
import BanditRLProof.RL.GenerativeSampling

/-!
Agarwal et al., June 27, 2026.
Proposition 2.4, pp. 24–26. Control the two optimal tables and evaluate a true optimizer in the empirical model.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]

/-- Test both signs of one fixed bounded function in every row. Dependence across rows is allowed. -/
theorem direction_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (X : S × A → Fin N → Ω → S)
    (hx : ∀ x i, Measurable (X x i)) (hi : ∀ x, iIndepFun (X x) μ)
    (hl : ∀ x i, μ.map (X x i) = P x) (f : S → ℝ) (hf : ∀ s, |f s| ≤ 1)
    {D : ℝ} (hd : 0 ≤ D) :
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - (2 * Fintype.card S * (Fintype.card A:ℝ)) *
        Real.exp (-(N:ℝ) * D^2 / 2) ≤ μ.real E ∧
      ∀ ω ∈ E, ‖rowShift P (sampledKernel X ω) f‖ ≤ D := by
  let z (b : Bool) (s : S) := if b then f s else -f s
  let bad := fun j : (S × A) × Bool =>
    {ω | D ≤ (∑ i, z j.2 (X j.1 i ω)) / N - ∫ s, z j.2 s ∂P j.1}
  have hm : MeasurableSet (⋃ j, bad j) := by
    apply MeasurableSet.iUnion
    intro j
    have hs : Measurable (fun ω => ∑ i, z j.2 (X j.1 i ω)) :=
      Finset.measurable_sum _ fun i _ => (measurable_of_countable (z j.2)).comp (hx _ i)
    exact measurableSet_le measurable_const ((hs.div_const _).sub measurable_const)
  have hb (j) : μ.real (bad j) ≤ Real.exp (-(N:ℝ) * D^2 / 2) :=
    upper_average μ (P j.1) (X j.1) (hx _) (hi _) (hl _) (z j.2)
      (fun s => by
        apply abs_le.mp
        unfold z
        split
        · exact hf s
        · rw [abs_neg]; exact hf s) hd
  refine ⟨(⋃ j, bad j)ᶜ,hm.compl,?_,?_⟩
  · have ha := (measureReal_iUnion_fintype_le (μ := μ) bad).trans (sum_le_sum fun j _ => hb j)
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_bool] at ha
    push_cast at ha
    linarith only [ha,probReal_add_probReal_compl (μ := μ) hm]
  · intro ω hw
    apply (pi_norm_le_iff_of_nonneg hd).2
    intro x
    have e (b : Bool) : (∑ i, z b (X x i ω)) / N - (∫ s, z b s ∂P x) ≤ D :=
      le_of_not_ge fun h => hw (Set.mem_iUnion.mpr ⟨(x,b),h⟩)
    have h := e true
    have k := e false
    simp only [z,ite_true,Bool.false_eq_true,ite_false,sum_neg_distrib,integral_neg,neg_div] at h k
    change ‖(∫ s, f s ∂P x) - ∫ s, f s ∂empiricalRow (fun i => X x i ω)‖ ≤ D
    rw [row_average,Real.norm_eq_abs,abs_le]
    constructor <;> linarith only [h,k]
end

section
/-- The two directions per row account for the factor of two inside the logarithm. -/
theorem direction_budget {m δ n : ℝ} (hm : 1 ≤ m) (hd : 0 < δ) (hl : δ < 1) (hn : 0 < n) :
    2*m * Real.exp (-n * (Real.sqrt (2 * Real.log (2*m/δ) / n))^2 / 2) = δ := by
  have ht : 0 < 2*m/δ := by positivity
  have hr := Real.log_nonneg (show 1 ≤ 2*m/δ from (le_div_iff₀ hd).mpr (by linarith))
  rw [Real.sq_sqrt (by positivity)]
  have h : -n * (2 * Real.log (2*m/δ) / n) / 2 = -Real.log (2*m/δ) := by field_simp
  rw [h,Real.exp_neg,Real.exp_log ht]
  field_simp
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]
    {r : S × A → ℝ} {γ : ℝ}

/-- Choose a deterministic stationary optimizer simultaneously for all initial states. -/
theorem optimal_rule [Nonempty A] (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    ∃ f : S → A, stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ =
      topV P r γ := by
  obtain ⟨f,hf,_⟩ := simultaneous P r γ hr hγ hlt inferInstance
  exact ⟨f,funext fun s => (hf s).1.trans (hf s).2⟩

/-- Multiplication by one minus the discount puts the optimal state value in the unit interval. -/
theorem optimal_scaled [Nonempty A] (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    |(1-γ) * topV P r γ s| ≤ 1 := by
  have hd := sub_pos.mpr hlt
  obtain ⟨f,hf⟩ := optimal_rule P hr hγ hlt
  rw [← hf,deterministic_consistency P f hr hγ hlt s]
  have h := actionValue_bounds P (Kernel.deterministic f (measurable_of_countable f)) hr hγ hlt (s,f s)
  rw [abs_of_nonneg (mul_nonneg hd.le h.1)]
  exact (mul_le_mul_of_nonneg_left h.2 hd.le).trans_eq (mul_inv_cancel₀ hd.ne')

omit [IsMarkovKernel P] in
/-- Use the inverse norm bound on each propagated vector separately. -/
theorem propagated_bound [DecidableEq S] [DecidableEq A] (hγ : 0 ≤ γ) (hlt : γ < 1)
    (v : S → ℝ) {D : ℝ}
    (h : ‖rowShift P H (fun s => (1-γ) * v s)‖ ≤ D) (f : S → A) :
    ‖propagatedShift P H γ v f‖ ≤ γ / (1-γ)^2 * D := by
  have hd := sub_pos.mpr hlt
  have hs : rowShift P H (fun s => (1-γ) * v s) = (1-γ) • rowShift P H v := by
    funext x
    simp only [rowShift,Pi.smul_apply,smul_eq_mul,integral_const_mul,mul_sub]
  rw [hs,norm_smul,Real.norm_of_nonneg hd.le] at h
  rw [propagatedShift,norm_smul,Real.norm_of_nonneg hγ]
  refine le_trans (mul_le_mul_of_nonneg_left
    (resolvent_bound (policyMatrix_stochastic H _) hγ hlt _) hγ) ?_
  have he : γ / (1-γ)^2 * D = γ * ((1-γ)⁻¹ * ((1-γ)⁻¹ * D)) := by field_simp
  rw [he]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    ((le_inv_mul_iff₀ hd).mpr h) (inv_nonneg.mpr hd.le)) hγ
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Proposition 2.4. The same event covers the optimal tables and all true optimal selectors evaluated in the sampled model. -/
theorem crude_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let H := sampledKernel X ω
    let Δ := γ / (1 - γ)^2 *
      Real.sqrt (2 * Real.log (2 * Fintype.card S * Fintype.card A / δ) / N)
    ‖topQ P r γ - topQ H r γ‖ ≤ Δ ∧
    ∀ f : S → A,
      stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ →
      ‖topQ P r γ - evalQ H r γ f‖ ≤ Δ := by
  classical
  intro hs ha hx hi hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  let D := Real.sqrt (2 * Real.log (2 * Fintype.card S * Fintype.card A / δ) / N)
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have hbudget := direction_budget hm hd hd' hn
  rw [← mul_assoc] at hbudget
  obtain ⟨E,he,hp,h⟩ := direction_event μ P X hx hi hl _ (optimal_scaled P hr hγ hlt)
    (show 0 ≤ D by unfold D; positivity)
  unfold D at hp
  rw [hbudget] at hp
  refine ⟨E,he,hp,?_⟩
  intro ω hω
  let H := sampledKernel X ω
  let Δ := γ / (1-γ)^2 * D
  have bound (f) : ‖propagatedShift P H γ (topV P r γ) f‖ ≤ Δ :=
    propagated_bound P H hγ hlt _ (h ω hω) f
  constructor
  · obtain ⟨f,hf⟩ := optimal_rule P hr hγ hlt
    obtain ⟨g,hg⟩ := optimal_rule H hr hγ hlt
    obtain ⟨hu,hl'⟩ := component_bounds P H r γ ha hr hγ hlt f g hf hg
    have hΔ := (norm_nonneg _).trans (bound f)
    apply (pi_norm_le_iff_of_nonneg hΔ).2
    intro x
    have b (a) := (pi_norm_le_iff_of_nonneg hΔ).mp (bound a) x
    simp only [Real.norm_eq_abs,abs_le] at b ⊢
    exact ⟨(b g).1.trans (hl' x),(hu x).trans (b f).2⟩
  · intro f hf
    rw [← optimal_pair P hr hγ hlt f hf]
    unfold evalQ
    rw [simulation P H r γ _ hr hγ hlt,hf]
    exact bound f
end

end BanditRLProof.DiscountedRL
