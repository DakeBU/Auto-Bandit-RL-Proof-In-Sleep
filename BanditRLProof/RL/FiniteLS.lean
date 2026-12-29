import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic
/-!
Agarwal et al., June 27, 2026, Lemma A.11 (printed pp. 191-192).
Prove the finite-class least-squares bound with the original constants for
all empirical minimizers. A fixed exponential tilt gives an alternative to
the square-root deviation in the intermediate display (A.1).
-/

open MeasureTheory
noncomputable section
namespace BanditRLProof.FiniteLS

section
variable {Ω X : Type*}

/-- Squared loss minus the squared loss of the regression function on the same row. -/
def excess (x : Ω → X) (y : Ω → ℝ) (m f : X → ℝ) (ω : Ω) : ℝ :=
  (f (x ω) - y ω)^2 - (m (x ω) - y ω)^2

/-- Total squared loss on a finite sample. -/
def sumLoss {n : ℕ} (x : Ω → X) (y : Ω → ℝ) (D : Fin n → Ω) (f : X → ℝ) : ℝ :=
  ∑ i, (f (x (D i)) - y (D i))^2

variable [MeasurableSpace Ω] [MeasurableSpace X]

/-- Bounded measurable response and conditional mean expressed through all bounded measurable input tests. -/
def regression (μ : Measure Ω) (x : Ω → X) (y : Ω → ℝ) (m : X → ℝ) (B : ℝ) : Prop :=
  0 < B ∧ Measurable x ∧ Measurable y ∧ Measurable m ∧
  (∀ᵐ ω ∂μ, y ω ∈ Set.Icc 0 B) ∧ (∀ a, m a ∈ Set.Icc 0 B) ∧
  ∀ h : X → ℝ, Measurable h → (∃ K, ∀ a, |h a| ≤ K) →
    (∫ ω, h (x ω) * (y ω - m (x ω)) ∂μ) = 0

/-- Population squared prediction error relative to the conditional mean. -/
def risk (μ : Measure Ω) (x : Ω → X) (m f : X → ℝ) : ℝ :=
  ∫ ω, (f (x ω) - m (x ω))^2 ∂μ

/-- Independent draws from the same one-row probability space. -/
def samples (μ : Measure Ω) [IsProbabilityMeasure μ] (n : ℕ) : Measure (Fin n → Ω) :=
  Measure.pi fun _ => μ

end

section
/-- Pointwise bounds on one excess loss and its square. -/
theorem loss_bounds {a b y B : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B)
    (hy : y ∈ Set.Icc 0 B) :
    |(a-y)^2 - (b-y)^2| ≤ B^2 ∧
    ((a-y)^2 - (b-y)^2)^2 ≤ 4 * B^2 * (a-b)^2 := by
  have aux (u : ℝ) (hu : u ∈ Set.Icc 0 B) : |u-y| ≤ B :=
    abs_le.mpr ⟨by linarith [hu.1,hy.2],by linarith [hu.2,hy.1]⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) (aux a ha) 2
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) (aux b hb) 2
  rw [sq_abs] at h₁ h₂
  refine ⟨abs_le.mpr ⟨by linarith [sq_nonneg (a-y)],by linarith [sq_nonneg (b-y)]⟩,?_⟩
  have hh : |a+b-2*y| ≤ 2*B :=
    abs_le.mpr ⟨by linarith [ha.1,hb.1,hy.2],by linarith [ha.2,hb.2,hy.1]⟩
  have hs := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs] at hs
  nlinarith only [mul_le_mul_of_nonneg_right hs (sq_nonneg (a-b))]

/-- The cubic remainder suffices to keep the quadratic coefficient below five eighths. -/
theorem small_exp {u : ℝ} (hu : |u| ≤ 1/5) :
    Real.exp u ≤ 1 + u + 5/8 * u^2 := by
  have h := (abs_le.mp (Real.exp_bound (hu.trans (by norm_num)) (n := 3) (by decide))).2
  norm_num [Finset.sum_range_succ,Nat.factorial] at h
  have hc : |u|^3 ≤ 1/5 * u^2 := by
    rw [pow_succ,sq_abs,mul_comm]
    exact mul_le_mul_of_nonneg_right hu (sq_nonneg u)
  linarith [sq_nonneg u]
end

section
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {x : Ω → X} {y : Ω → ℝ} {m f : X → ℝ} {B : ℝ}

/-- A measurable bounded predictor has integrable squared error. -/
theorem risk_integrable (h : regression μ x y m B)
    (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 B) :
    Integrable (fun ω => (f (x ω) - m (x ω))^2) μ := by
  obtain ⟨_,hx,_,hm,_,hr,_⟩ := h
  apply Integrable.of_bound (by fun_prop) (B^2)
  filter_upwards with ω
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
  simpa only [sub_self,zero_pow (by decide : 2 ≠ 0),sub_zero,abs_of_nonneg (sq_nonneg (f (x ω) - m (x ω)))]
    using (loss_bounds (hb (x ω)) (hr (x ω)) (hr (x ω))).1

omit [IsProbabilityMeasure μ] in
/-- The excess loss is measurable and bounded by the squared response range almost surely. -/
theorem excess_range (h : regression μ x y m B)
    (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 B) :
    Measurable (excess x y m f) ∧ (∀ᵐ ω ∂μ, |excess x y m f ω| ≤ B^2) := by
  obtain ⟨_,hx,hy,hm,hbY,hr,_⟩ := h
  refine ⟨by unfold excess; fun_prop,?_⟩
  filter_upwards [hbY] with ω hw
  exact (loss_bounds (hb (x ω)) (hr (x ω)) hw).1

/-- The conditional-mean identity cancels the cross term. -/
theorem excess_mean (h : regression μ x y m B)
    (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 B) :
    (∫ ω, excess x y m f ω ∂μ) = risk μ x m f := by
  have hi := risk_integrable h hf hb
  obtain ⟨hme,hbound⟩ := excess_range h hf hb
  have he : Integrable (excess x y m f) μ := by
    apply Integrable.of_bound hme.aestronglyMeasurable (B^2)
    simpa only [Real.norm_eq_abs] using hbound
  obtain ⟨_,_,_,hm,_,hr,horth⟩ := h
  have hz := horth (fun a => 2 * (m a - f a)) (by fun_prop) (by
    refine ⟨2*B, fun a => abs_le.mpr ⟨?_,?_⟩⟩
    · linarith [(hb a).2,(hr a).1]
    · linarith [(hb a).1,(hr a).2])
  apply sub_eq_zero.mp
  unfold risk
  rw [← integral_sub he hi,← hz]
  apply integral_congr_ae
  filter_upwards with ω
  unfold excess
  ring

/-- The second moment is at most four times the squared response scale times risk. -/
theorem excess_moments :
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → ℝ) (m : X → ℝ)
    (B : ℝ) (f : X → ℝ),
    regression μ x y m B → Measurable f → (∀ a, f a ∈ Set.Icc 0 B) →
    (∀ᵐ ω ∂μ, |excess x y m f ω| ≤ B^2) ∧
    (∫ ω, excess x y m f ω ∂μ) = risk μ x m f ∧
    (∫ ω, (excess x y m f ω)^2 ∂μ) ≤ 4 * B^2 * risk μ x m f := by
  intro Ω X _ _ μ _ x y m B f h hf hb
  obtain ⟨hme,hbZ⟩ := excess_range h hf hb
  refine ⟨hbZ,excess_mean h hf hb,?_⟩
  have hi := (risk_integrable h hf hb).const_mul (4 * B^2)
  have hs : Integrable (fun ω => excess x y m f ω ^ 2) μ := by
    apply Integrable.of_bound (by fun_prop) ((B^2)^2)
    filter_upwards [hbZ] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  unfold risk
  rw [← integral_const_mul]
  apply integral_mono_ae hs hi
  obtain ⟨_,_,_,_,hy,hr,_⟩ := h
  filter_upwards [hy] with ω hw
  exact (loss_bounds (hb (x ω)) (hr (x ω)) hw).2
end

section
/-- Scaling by five times the squared range puts the signed loss in the small interval. -/
theorem tilt_range {B s z : ℝ} (hp : 0 < B) (hs : |s| = 1) (hz : |z| ≤ B^2) :
    |s / (5*B^2) * z| ≤ 1/5 := by
  have hd : 0 < 5*B^2 := by positivity
  rw [abs_mul,abs_div,hs,abs_of_pos hd,div_mul_eq_mul_div,div_le_iff₀ hd]
  linarith

/-- The second moment term contributes at most half the risk in the tilted exponent. -/
theorem tilt_budget {B s u v : ℝ} (hp : 0 < B) (hs : |s| = 1) (hv : v ≤ 4*B^2*u) :
    1 + s / (5*B^2) * u + (5/8 * (s / (5*B^2))^2) * v ≤
      Real.exp (s / (5*B^2) * u + u / (10*B^2)) := by
  have he : s^2 = 1 := by rw [← sq_abs,hs,one_pow]
  apply le_trans _ (Real.add_one_le_exp _)
  have heq : (5/8 * (s / (5*B^2))^2) * (4*B^2*u) = u / (10*B^2) := by
    rw [div_pow,he]
    field_simp
    ring
  rw [← heq]
  linarith only [mul_le_mul_of_nonneg_left hv (show 0 ≤ 5/8 * (s / (5*B^2))^2 by positivity)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- A signed exponential moment bound using only an almost-sure range and the two moments. -/
theorem tilted_moment {Z : Ω → ℝ} {s B u : ℝ} (hp : 0 < B) (hs : |s| = 1)
    (hm : Measurable Z) (hb : ∀ᵐ ω ∂μ, |Z ω| ≤ B^2)
    (hu : (∫ ω, Z ω ∂μ) = u) (hv : (∫ ω, (Z ω)^2 ∂μ) ≤ 4 * B^2 * u) :
    Integrable (fun ω => Real.exp (s / (5*B^2) * Z ω)) μ ∧
    (∫ ω, Real.exp (s / (5*B^2) * Z ω) ∂μ) ≤
      Real.exp (s / (5*B^2) * u + u / (10*B^2)) := by
  let t := s / (5*B^2)
  have hi : Integrable Z μ := by
    apply Integrable.of_bound hm.aestronglyMeasurable (B^2)
    simpa only [Real.norm_eq_abs] using hb
  have hj : Integrable (fun ω => (Z ω)^2) μ := by
    apply Integrable.of_bound (by fun_prop) ((B^2)^2)
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hk : Integrable (fun ω => Real.exp (t * Z ω)) μ := by
    apply Integrable.of_bound (by fun_prop) (Real.exp (1/5))
    filter_upwards [hb] with ω hw
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr ((le_abs_self _).trans (tilt_range hp hs hw))
  refine ⟨hk,?_⟩
  have h₁ : Integrable (fun ω => 1 + t * Z ω) μ := (integrable_const (1:ℝ) (μ := μ)).add (hi.const_mul t)
  have h₂ := hj.const_mul (5/8 * t^2)
  have haux : (∫ ω, Real.exp (t * Z ω) ∂μ) ≤
      ∫ ω, 1 + t * Z ω + 5/8 * t^2 * (Z ω)^2 ∂μ := by
    apply integral_mono_ae hk (h₁.add h₂)
    filter_upwards [hb] with ω hw
    have h := small_exp (tilt_range hp hs hw)
    rw [mul_pow,← mul_assoc (5/8) _ _] at h
    exact h
  rw [integral_add h₁ h₂, integral_add (integrable_const _) (hi.const_mul t),
    integral_const_mul,integral_const_mul,integral_const,probReal_univ,one_smul,hu] at haux
  exact haux.trans (tilt_budget hp hs hv)
end

section
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Independence multiplies exponential moments. Markov's inequality gives the tail. -/
theorem product_tail {Z : Ω → ℝ} {t c : ℝ} (n : ℕ) (L : ℝ)
    (hi : Integrable (fun ω => Real.exp (t * Z ω)) μ)
    (hm : (∫ ω, Real.exp (t * Z ω) ∂μ) ≤ Real.exp c) :
    (samples μ n).real {D | (n:ℝ)*c + L ≤ t * ∑ i, Z (D i)} ≤ Real.exp (-L) := by
  let W := fun D : Fin n → Ω => ∏ i, Real.exp (t * Z (D i))
  have hw : Integrable W (samples μ n) :=
    Integrable.fintype_prod (f := fun _ : Fin n => fun ω => Real.exp (t * Z ω))
      (μ := fun _ => μ) (fun _ => hi)
  have hu : (∫ D, W D ∂samples μ n) ≤ Real.exp ((n:ℝ)*c) := by
    unfold W samples
    rw [integral_fintype_prod_eq_pow (ι := Fin n) (μ := μ) (fun ω => Real.exp (t * Z ω)), Fintype.card_fin, Real.exp_nat_mul]
    exact pow_le_pow_left₀ (integral_nonneg fun _ => (Real.exp_pos _).le) hm _
  have hn : 0 ≤ᵐ[samples μ n] W :=
    Filter.Eventually.of_forall fun D => Finset.prod_nonneg fun i _ => (Real.exp_pos _).le
  have he : {D : Fin n → Ω | (n:ℝ)*c + L ≤ t * ∑ i, Z (D i)} =
      {D | Real.exp ((n:ℝ)*c + L) ≤ W D} := by
    ext D
    simp only [Set.mem_setOf_eq,W,← Real.exp_sum,← Finset.mul_sum,Real.exp_le_exp]
  rw [he,← mul_le_mul_iff_right₀ (Real.exp_pos ((n:ℝ)*c + L)),← Real.exp_add,add_neg_cancel_right]
  exact (mul_meas_ge_le_integral_of_nonneg hn hw _).trans hu

/-- Rewrite a signed deviation threshold in the units of the exponential moment. -/
theorem threshold_scale {B : ℝ} (hp : 0 < B) (n : ℕ) (s u v L : ℝ) :
    (n:ℝ)*u/2 + 5*B^2*L ≤ s*(v-(n:ℝ)*u) ↔
    (n:ℝ) * (s/(5*B^2)*u + u/(10*B^2)) + L ≤ s/(5*B^2)*v := by
  field_simp
  constructor <;> intro h <;> linarith only [h]
end

section
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {x : Ω → X} {y : Ω → ℝ} {m f : X → ℝ} {B : ℝ}

/-- One sign at a time, with the half-risk threshold used in the final comparison. -/
theorem signed_tail :
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → ℝ) (m : X → ℝ)
    (B : ℝ) (f : X → ℝ) (n : ℕ) (L s : ℝ),
    regression μ x y m B → Measurable f → (∀ a, f a ∈ Set.Icc 0 B) → |s| = 1 →
    (samples μ n).real {D |
      (n:ℝ) * risk μ x m f / 2 + 5 * B^2 * L ≤
        s * ((∑ i, excess x y m f (D i)) - (n:ℝ) * risk μ x m f)} ≤ Real.exp (-L) := by
  intro Ω X _ _ μ _ x y m B f n L s h hf hb hs
  obtain ⟨hm,hbZ⟩ := excess_range h hf hb
  obtain ⟨_,hu,hv⟩ := excess_moments μ x y m B f h hf hb
  obtain ⟨hi,he⟩ := tilted_moment h.1 hs hm hbZ hu hv
  simp_rw [threshold_scale h.1 n]
  exact product_tail n L hi he

/-- Either sign of the empirical excess can deviate from the population risk. -/
def outside (μ : Measure Ω) (x : Ω → X) (y : Ω → ℝ) (m : X → ℝ)
    (B : ℝ) (n : ℕ) (L : ℝ) (f : X → ℝ) : Set (Fin n → Ω) :=
  {D | (n:ℝ) * risk μ x m f / 2 + 5 * B^2 * L ≤
    |(∑ i, excess x y m f (D i)) - (n:ℝ) * risk μ x m f|}

omit [IsProbabilityMeasure μ] in
/-- Measurability of the failure set for a fixed candidate. -/
theorem outside_measurable (h : regression μ x y m B)
    (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 B) (n : ℕ) (L : ℝ) :
    MeasurableSet (outside μ x y m B n L f) := by
  have hm := (excess_range h hf hb).1
  apply measurableSet_le measurable_const
  apply continuous_abs.measurable.comp
  exact (Finset.measurable_sum Finset.univ fun i _ => hm.comp (measurable_pi_apply i)).sub
    measurable_const

/-- Combine the two tails for a fixed candidate without selecting a minimizer. -/
theorem outside_bound (h : regression μ x y m B)
    (hf : Measurable f) (hb : ∀ a, f a ∈ Set.Icc 0 B) (n : ℕ) (L : ℝ) :
    (samples μ n).real (outside μ x y m B n L f) ≤ 2 * Real.exp (-L) := by
  let E := fun s : ℝ => {D : Fin n → Ω |
    (n:ℝ) * risk μ x m f / 2 + 5 * B^2 * L ≤
      s * ((∑ i, excess x y m f (D i)) - (n:ℝ) * risk μ x m f)}
  have ht (s : ℝ) (hs : |s| = 1) : (samples μ n).real (E s) ≤ Real.exp (-L) :=
    signed_tail μ x y m B f n L s h hf hb hs
  have he : outside μ x y m B n L f = E 1 ∪ E (-1) := by
    ext D
    simp only [outside,E,Set.mem_setOf_eq,Set.mem_union,abs_eq_max_neg,le_max_iff,
      one_mul,neg_one_mul]
  rw [he,two_mul]
  exact (measureReal_union_le _ _).trans (add_le_add (ht 1 (by simp)) (ht (-1) (by simp)))
end

section
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X] {μ : Measure Ω}
  [IsProbabilityMeasure μ] {x : Ω → X} {y : Ω → ℝ} {m f : X → ℝ} {B : ℝ}

/-- The logarithmic confidence radius accounts for two signs per candidate. -/
theorem log_cost {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : 0 < δ) :
    (N:ℝ) * (2 * Real.exp (-Real.log (2 * (N:ℝ) / δ))) = δ := by
  rw [Real.exp_neg,Real.exp_log (by positivity)]
  have hp : 0 < (N:ℝ) := by exact_mod_cast hN
  field_simp

/-- With high probability no candidate in the finite class violates the two-sided bound. -/
theorem simultaneous (h : regression μ x y m B) {F : Finset (X → ℝ)}
    (hne : F.Nonempty) (hf : ∀ f ∈ F, Measurable f ∧ ∀ a, f a ∈ Set.Icc 0 B)
    (n : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    1-δ ≤ (samples μ n).real
      (⋃ f ∈ F, outside μ x y m B n (Real.log (2 * (F.card : ℝ) / δ)) f)ᶜ := by
  haveI : IsProbabilityMeasure (samples μ n) := by unfold samples; infer_instance
  let L := Real.log (2 * (F.card : ℝ) / δ)
  let E := outside μ x y m B n L
  have hm : MeasurableSet (⋃ f ∈ F, E f) :=
    F.measurableSet_biUnion fun f hh =>
      outside_measurable h (hf f hh).1 (hf f hh).2 n L
  rw [probReal_compl_eq_one_sub hm]
  apply sub_le_sub_left
  calc
    _ ≤ ∑ f ∈ F, (samples μ n).real (E f) := measureReal_biUnion_finset_le F E
    _ ≤ ∑ _f ∈ F, 2 * Real.exp (-L) := Finset.sum_le_sum fun f hh =>
      outside_bound h (hf f hh).1 (hf f hh).2 n L
    _ = δ := by
      rw [Finset.sum_const,nsmul_eq_mul]
      exact log_cost (Finset.card_pos.mpr hne) hδ

omit [MeasurableSpace Ω] [MeasurableSpace X] in
/-- Cancel the empirical loss of the regression function. It need not be a candidate. -/
theorem sum_excess {n : ℕ} (x : Ω → X) (y : Ω → ℝ) (m f : X → ℝ) (D : Fin n → Ω) :
    (∑ i, excess x y m f (D i)) = sumLoss x y D f - sumLoss x y D m := by
  simp only [excess,sumLoss,Finset.sum_sub_distrib]

omit [IsProbabilityMeasure μ] [MeasurableSpace X] in
/-- Compare two functions on the common event, allowing tied empirical losses. -/
theorem compare_on_event {n : ℕ} (hn : 0 < n) {D : Fin n → Ω} {L : ℝ} {g : X → ℝ}
    (hf : D ∉ outside μ x y m B n L f) (hg : D ∉ outside μ x y m B n L g)
    (he : sumLoss x y D f ≤ sumLoss x y D g) :
    risk μ x m f ≤ 20 * B^2 * L / n + 3 * risk μ x m g := by
  simp only [outside,Set.mem_setOf_eq,not_le,abs_lt,sum_excess] at hf hg
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [← sub_le_iff_le_add,le_div_iff₀ hp]
  linarith only [hf.1,hg.2,he]

/-- Lemma A.11, simultaneously for all empirical minimizers of a nonempty finite class. -/
theorem erm_bound :
  ∀ {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (x : Ω → X) (y : Ω → ℝ) (m : X → ℝ)
    (B : ℝ) (F : Finset (X → ℝ)) (n : ℕ) (δ : ℝ),
    regression μ x y m B → F.Nonempty →
    (∀ f ∈ F, Measurable f ∧ ∀ a, f a ∈ Set.Icc 0 B) →
    0 < n → 0 < δ → δ < 1 →
    1 - δ ≤ (samples μ n).real {D | ∀ f ∈ F,
      (∀ g ∈ F, sumLoss x y D f ≤ sumLoss x y D g) →
      risk μ x m f ≤ 20 * B^2 * Real.log (2 * (F.card : ℝ) / δ) / n +
        3 * sInf (risk μ x m '' (F : Set (X → ℝ)))} := by
  intro Ω X _ _ μ _ x y m B F n δ h hne hf hn hδ _
  haveI : IsProbabilityMeasure (samples μ n) := by unfold samples; infer_instance
  apply (simultaneous h hne hf n hδ).trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro D hD f hh he
  obtain ⟨g,hg,hl⟩ := F.exists_min_image (risk μ x m) hne
  have hmin : IsLeast (risk μ x m '' (F : Set (X → ℝ))) (risk μ x m g) := by
    refine ⟨⟨g,hg,rfl⟩,?_⟩
    rintro _ ⟨u,hu,rfl⟩
    exact hl u hu
  rw [hmin.csInf_eq]
  have hgood : ∀ u ∈ F, D ∉ outside μ x y m B n (Real.log (2 * (F.card : ℝ) / δ)) u :=
    fun u hu hd => hD (Set.mem_iUnion₂.mpr ⟨u,hu,hd⟩)
  exact compare_on_event hn (hgood f hh) (hgood g hg) (he g hg)
end

section
variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    {x : Ω → X} {y : Ω → ℝ} {m f : X → ℝ} {B : ℝ}

/-- A finite conjunction of measurable tests is measurable. -/
theorem all_tests {ι : Type*} {F : Finset ι} {p : Ω → ι → Prop}
    (h : ∀ i ∈ F, MeasurableSet {ω | p ω i}) :
    MeasurableSet {ω | ∀ i ∈ F, p ω i} := by
  have he : {ω | ∀ i ∈ F, p ω i} = ⋂ i ∈ F, {ω | p ω i} := by ext; simp
  rw [he]
  exact F.measurableSet_biInter h

/-- For a fixed predictor, the empirical loss is measurable on the whole sample. -/
theorem sum_measurable (n : ℕ) (hx : Measurable x) (hy : Measurable y)
    (hf : Measurable f) : Measurable (fun D : Fin n → Ω => sumLoss x y D f) := by
  unfold sumLoss
  fun_prop

/-- The event testing every empirical minimizer is measurable without choosing one. -/
theorem success_measurable (n : ℕ) (hx : Measurable x) (hy : Measurable y)
    {F : Finset (X → ℝ)} (hf : ∀ f ∈ F, Measurable f) (R : (X → ℝ) → Prop) :
    MeasurableSet {D : Fin n → Ω | ∀ f ∈ F,
      (∀ g ∈ F, sumLoss x y D f ≤ sumLoss x y D g) → R f} := by
  apply all_tests
  intro f h
  by_cases hr : R f
  · simp [hr]
  · simp only [hr,imp_false]
    apply MeasurableSet.compl
    apply all_tests
    intro g hg
    exact measurableSet_le (sum_measurable n hx hy (hf _ h)) (sum_measurable n hx hy (hf _ hg))

/-- The population risk is the squared error under the input marginal. -/
theorem marginal_risk (μ : Measure Ω) (hx : Measurable x) (hm : Measurable m) (hf : Measurable f) :
    risk μ x m f = ∫ a, (f a - m a)^2 ∂μ.map x := by
  rw [integral_map hx.aemeasurable (by fun_prop)]
  rfl
end

end BanditRLProof.FiniteLS
