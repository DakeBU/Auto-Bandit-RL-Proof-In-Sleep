import BanditRLProof.RL.DirectionalPlanning
import BanditRLProof.RL.ReturnVariance

/-!
Agarwal et al., June 27, 2026, pp. 30–31. Compare true variance with both empirical variances.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [MeasurableSingletonClass S]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]

/-- An empirical comparison that permits both functions to depend on the observed row. -/
theorem change_center (u w : S → ℝ) {d : ℝ} (hd : ∀ s, |u s - w s| ≤ d) (x : S × A) :
    rowVariance H u x ≤ 2 * rowVariance H w x + 2*d^2 := by
  let a := ∫ s, w s ∂H x
  have h := integral_mono (table_integrable (fun s => (u s - a)^2) (H x))
    (table_integrable (fun s => 2 * (w s - a)^2 + 2*d^2) (H x)) (by
      intro s
      have he := sq_le_sq.mpr ((hd s).trans (le_abs_self _))
      nlinarith only [he,sq_nonneg (u s - w s - (w s - a))])
  rw [integral_add (table_integrable _ _) (integrable_const _),integral_const_mul,
    integral_const,probReal_univ,one_smul,
    centered_second _ u (table_integrable _ _) (table_integrable _ _) a,
    centered_second _ w (table_integrable _ _) (table_integrable _ _) a] at h
  unfold rowVariance
  unfold a at h
  nlinarith only [h,sq_nonneg ((∫ s, u s ∂H x) - ∫ s, w s ∂H x)]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]

/-- Control the variance difference with two fixed moment errors. -/
theorem shift_variance (u : S → ℝ) {c t : ℝ} (hc : 0 < c) (hu : ∀ s, |c * u s| ≤ 1)
    (h₁ : ‖rowShift P H (fun s => c * u s)‖ ≤ t)
    (h₂ : ‖rowShift P H (fun s => (c * u s)^2)‖ ≤ t) (x : S × A) :
    rowVariance P u x ≤ rowVariance H u x + c⁻¹ ^ 2 * (3*t) := by
  have m (ν : Measure S) [IsProbabilityMeasure ν] :
      |c * ∫ s, u s ∂ν| ≤ 1 := by
    rw [← integral_const_mul]
    refine (abs_integral_le_integral_abs).trans ?_
    simpa using integral_mono (table_integrable (fun s => |c * u s|) ν)
      (integrable_const (1:ℝ)) hu
  have a := (norm_le_pi_norm _ x).trans h₁
  have b := (norm_le_pi_norm _ x).trans h₂
  simp only [Real.norm_eq_abs,rowShift,mul_pow,integral_const_mul] at a b
  have e := (abs_mul (c * (∫ s, u s ∂H x) + c * ∫ s, u s ∂P x)
    (c * (∫ s, u s ∂P x) - c * ∫ s, u s ∂H x)).le.trans
      (mul_le_mul ((abs_add_le _ _).trans (add_le_add (m (H x)) (m (P x)))) a
        (abs_nonneg _) (by norm_num))
  apply (mul_le_mul_iff_right₀ (pow_pos hc 2)).mp
  rw [mul_add,← mul_assoc (c^2) (c⁻¹ ^ 2),← mul_pow,mul_inv_cancel₀ hc.ne',one_pow,one_mul]
  unfold rowVariance
  linarith only [(abs_le.mp e).1,(abs_le.mp b).2]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P H : Kernel (S × A) S) [IsMarkovKernel P] [IsMarkovKernel H]

/-- Compare the same true selector, then the two optimal values using their own selectors. -/
theorem state_errors [Nonempty A] {r : S × A → ℝ} {γ d : ℝ}
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (h : ‖topQ P r γ - topQ H r γ‖ ≤ d ∧
      ∀ f : S → A,
        stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ →
        ‖topQ P r γ - evalQ H r γ f‖ ≤ d) :
    (∀ f : S → A,
      stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ →
      ∀ s, |topV P r γ s -
        stateValue H (Kernel.deterministic f (measurable_of_countable f)) r γ s| ≤ d) ∧
    ∀ s, |topV P r γ s - topV H r γ s| ≤ d := by
  constructor
  · intro f hf s
    have b := (norm_le_pi_norm _ (s,f s)).trans (h.2 f hf)
    rw [Pi.sub_apply,← optimal_pair P hr hγ hlt f hf,Real.norm_eq_abs] at b
    rw [← hf,deterministic_consistency P f hr hγ hlt,deterministic_consistency H f hr hγ hlt]
    exact b
  · intro s
    obtain ⟨v,q,f,c⟩ := candidate_exists P hr hγ hlt
    obtain ⟨w,p,g,a⟩ := candidate_exists H hr hγ hlt
    obtain ⟨hq,hv,_⟩ := c.identify hr hγ hlt
    obtain ⟨hp,hw,_⟩ := a.identify hr hγ hlt
    have b (i : A) : -d ≤ q (s,i) - p (s,i) ∧ q (s,i) - p (s,i) ≤ d := by
      have k := (norm_le_pi_norm _ (s,i)).trans h.1
      rw [Pi.sub_apply,Real.norm_eq_abs,hq,hp,abs_le] at k
      exact k
    rw [hv,hw,abs_le]
    constructor
    · linarith only [(b (g s)).1,c.upper s (g s),a.best s]
    · linarith only [(b (f s)).2,a.upper s (f s),c.best s]
end

section
/-- Combine the moment error with the squared cost of replacing the value. -/
theorem variation_budget {L n γ : ℝ} (hn : 0 < n) (hl : 0 ≤ L)
    (hγ : 0 ≤ γ) (hlt : γ < 1) :
    let t := Real.sqrt (2*L/n)
    let d := γ/(1-γ)^2 * t
    (1-γ)⁻¹ ^ 2 * (3*t) + 2*d^2 ≤
      (1-γ)⁻¹ ^ 2 * Real.sqrt (18*L/n) + (1-γ)⁻¹ ^ 4 * (4*L/n) := by
  intro t d
  have he : Real.sqrt (18*L/n) = 3*t := by
    rw [show 18*L/n = 3^2*(2*L/n) by ring,
      Real.sqrt_mul (by norm_num),Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 3)]
  rw [he]
  apply add_le_add le_rfl
  have e : 2*d^2 = γ^2 * ((1-γ)⁻¹ ^ 4 * (4*L/n)) := by
    unfold d t
    rw [mul_pow,Real.sq_sqrt (by positivity)]
    simp only [div_eq_mul_inv,← inv_pow]
    ring
  rw [e]
  exact mul_le_of_le_one_left (by positivity) (by nlinarith)
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Lemma 2.13 for both empirical values and every true optimal selector. -/
theorem variation_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let H := sampledKernel X ω
    let L := Real.log (6 * Fintype.card S * Fintype.card A / δ)
    let D := (1-γ)⁻¹ ^ 2 * Real.sqrt (18*L/N) + (1-γ)⁻¹ ^ 4 * (4*L/N)
    (∀ f : S → A,
      stateValue P (Kernel.deterministic f (measurable_of_countable f)) r γ = topV P r γ →
      ∀ x, rowVariance P (topV P r γ) x ≤
        2 * rowVariance H (stateValue H (Kernel.deterministic f (measurable_of_countable f)) r γ) x + D) ∧
    ∀ x, rowVariance P (topV P r γ) x ≤ 2 * rowVariance H (topV H r γ) x + D := by
  intro hs ha hx hi hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  let L := Real.log (6 * Fintype.card S * Fintype.card A / δ)
  let t := Real.sqrt (2*L/N)
  let u := topV P r γ
  have hL : 0 ≤ L := Real.log_nonneg ((le_div_iff₀ hd).mpr (by linarith))
  have ht : 0 ≤ t := Real.sqrt_nonneg _
  have de : 0 < δ/3 := by positivity
  have dl : δ/3 < 1 := by linarith
  have q : 2 * (Fintype.card S:ℝ) * Fintype.card A / (δ/3) =
      6 * Fintype.card S * Fintype.card A / δ := by ring
  have hc := direction_budget hm de dl hn
  rw [← mul_assoc,q] at hc
  have hu := optimal_scaled P hr hγ hlt
  have hsquare (s) : |((1-γ)*u s)^2| ≤ 1 := by
    rw [abs_of_nonneg (sq_nonneg _)]
    exact (sq_le_sq.mpr ((hu s).trans (le_abs_self _))).trans_eq (one_pow 2)
  obtain ⟨E,me,pe,he⟩ := direction_event μ P X hx hi hl _ hu ht
  obtain ⟨F,mf,pf,hf⟩ := direction_event μ P X hx hi hl _ hsquare ht
  unfold t L at pe pf
  rw [hc] at pe pf
  obtain ⟨G,mg,pg,hg⟩ := crude_results μ P X r γ (δ/3) hs ha hx hi hl hr hγ hlt de dl
  simp only [q] at hg
  refine ⟨(E ∩ F) ∩ G,(me.inter mf).inter mg,?_,?_⟩
  · have h₁ := measureReal_union_add_inter (μ := μ) (s := E) mf
    have h₂ := measureReal_union_add_inter (μ := μ) (s := E ∩ F) mg
    linarith only [pe,pf,pg,h₁,h₂,measureReal_le_one (μ := μ) (s := E ∪ F),
      measureReal_le_one (μ := μ) (s := (E ∩ F) ∪ G)]
  intro ω hw
  let H := sampledKernel X ω
  have b := state_errors P H hr hγ hlt (hg ω hw.2)
  have bound (w : S → ℝ) (e : ∀ s, |u s - w s| ≤ γ/(1-γ)^2*t) (x : S × A) :
      rowVariance P u x ≤ 2 * rowVariance H w x +
        ((1-γ)⁻¹ ^ 2 * Real.sqrt (18*L/N) + (1-γ)⁻¹ ^ 4 * (4*L/N)) := by
    have a := shift_variance P H u (sub_pos.mpr hlt) hu (he ω hw.1.1) (hf ω hw.1.2) x
    have j := change_center H u w e x
    have k := variation_budget hn hL hγ hlt
    dsimp only at k
    unfold t at a j
    linarith only [a,j,k]
  exact ⟨fun f ho => bound _ (b.1 f ho),bound _ b.2⟩
end

end BanditRLProof.DiscountedRL
