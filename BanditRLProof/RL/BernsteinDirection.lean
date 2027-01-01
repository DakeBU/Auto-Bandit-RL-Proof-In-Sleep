import BanditRLProof.RL.DirectionalPlanning
import BanditRLProof.RL.ReturnVariance

/-!
Agarwal et al., June 27, 2026, p. 29. Variance-sensitive concentration in the true optimal direction.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
/-- Quadratic remainder with an adjustable radius below two. -/
theorem exp_rational {x b : ℝ} (hx : |x| ≤ b) (hb : b < 2) :
    Real.exp x ≤ 1 + x + x^2 / (2-b) := by
  have hb0 := (abs_nonneg x).trans hx
  have hs := NormedSpace.expSeries_div_hasSum_exp x
  rw [← Real.exp_eq_exp_ℝ] at hs
  have ht := hs.summable
  have h1 := (summable_nat_add_iff 2).mpr ht
  have hg := hasSum_geometric_of_lt_one (by positivity : 0 ≤ b/2) (by linarith : b/2 < 1)
  have h2 := hg.mul_left (x^2/2)
  have a (n : ℕ) : 2 * (2:ℝ)^n ≤ (Nat.factorial (n+2) : ℝ) := by
    induction n with
    | zero => norm_num [Nat.factorial]
    | succ n ih =>
      rw [show n.succ+2=n+2+1 from rfl,Nat.factorial_succ,pow_succ]
      push_cast
      nlinarith [Nat.cast_nonneg (α := ℝ) n,show 0 ≤ (Nat.factorial (n+2):ℝ) by positivity]
  have h (n : ℕ) :
      x^(n+2)/(Nat.factorial (n+2):ℝ) ≤ x^2/2*(b/2)^n := by
    have hp := pow_le_pow_left₀ (abs_nonneg x) hx n
    have hv := (le_abs_self (x^n)).trans (by rw [abs_pow]; exact hp : |x^n| ≤ b^n)
    calc
      _ ≤ b^n*x^2/(Nat.factorial (n+2):ℝ) := by
        rw [pow_add]
        exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hv (sq_nonneg _)) (by positivity)
      _ ≤ b^n*x^2/(2*2^n) := div_le_div_of_nonneg_left (by positivity) (by positivity) (a n)
      _ = _ := by rw [div_pow];ring
  have he := h1.tsum_le_tsum h h2.summable
  rw [h2.tsum_eq] at he
  have hr : x^2/2 * (1-b/2)⁻¹ = x^2/(2-b) := by
    rw [show 1-b/2=(2-b)/2 by ring,inv_div]
    ring
  rw [hr] at he
  rw [← hs.tsum_eq,← ht.sum_add_tsum_nat_add 2]
  simpa [sum_range_succ] using add_le_add_right he (1+x)
end

section
/-- Choose the exponential tilt without dividing by the variance. -/
theorem bernstein_tilt {n v B L : ℝ} (hn : 0 < n) (hv : 0 ≤ v) (hb : 0 < B) (hl : 0 < L) :
    ∃ t : ℝ, 0 ≤ t ∧ t*B < 2 ∧
      -t * (n * (Real.sqrt (2*L/n) * Real.sqrt v + B * (2*L/(3*n)))) +
        n * (t^2 / (2-t*B) * v) ≤ -L := by
  let u := n * (Real.sqrt (2*L/n) * Real.sqrt v)
  have hu : 0 ≤ u := by unfold u; positivity
  have hu2 : u^2 = 2*L*n*v := by
    unfold u
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt hv]
    field_simp
  let a := u + 4*B*L/3
  have ha : 0 < a := by unfold a; positivity
  let t := 2*L/a
  have ht : 0 < t := by unfold t; positivity
  have hB : t*B < 2 := by
    rw [show t=2*L/a from rfl,div_mul_eq_mul_div,div_lt_iff₀ ha]
    unfold a
    nlinarith [mul_pos hb hl]
  refine ⟨t,ht.le,hB,?_⟩
  have he : t*a = 2*L := div_mul_cancel₀ _ ha.ne'
  have e : t*n*v ≤ u/2*(2-t*B) := by
    have h := congrArg (fun x : ℝ => x*n*v) he
    dsimp only at h
    have hh : t*n*v*a = u^2 := by linarith only [h,hu2]
    apply (mul_le_mul_iff_left₀ ha).mp
    rw [hh]
    have k := congrArg (fun x : ℝ => x*B*u) he
    dsimp only at k
    unfold a at k ⊢
    linarith only [k,show 0 ≤ B*L*u by positivity]
  have e' : n * (t^2 / (2-t*B) * v) ≤ t*u/2 := by
    rw [div_mul_eq_mul_div,← mul_div_assoc,div_le_iff₀ (by linarith : 0 < 2-t*B)]
    linarith only [mul_le_mul_of_nonneg_left e ht.le]
  have hx : n * (Real.sqrt (2*L/n) * Real.sqrt v + B * (2*L/(3*n))) = u + 2*B*L/3 := by
    unfold u
    field_simp
  rw [hx]
  unfold a at he
  linarith only [e',he]
end

section
variable {S Ω : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {N : ℕ} [NeZero N]

/-- One centered observation with a finite discrete law. -/
theorem bernstein_mgf (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure S) [IsProbabilityMeasure ν] (X : Ω → S) (hx : Measurable X)
    (hl : μ.map X = ν) (f : S → ℝ) {B v t : ℝ}
    (hb : ∀ s, |f s| ≤ B) (hm : (∫ s, f s ∂ν) = 0) (hv : (∫ s, (f s)^2 ∂ν) = v)
    (ht : 0 ≤ t) (hd : t*B < 2) :
    mgf (fun ω => f (X ω)) μ t ≤ Real.exp (t^2 / (2-t*B) * v) := by
  let c := t^2 / (2-t*B)
  have e (s) : Real.exp (t*f s) ≤ 1 + t*f s + c*(f s)^2 := by
    have hs : |t*f s| ≤ t*B := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left (hb s) ht
    refine le_trans (exp_rational hs hd) ?_
    unfold c
    apply le_of_eq
    ring
  have eq : mgf (fun ω => f (X ω)) μ t = ∫ s, Real.exp (t*f s) ∂ν := by
    rw [← hl,integral_map hx.aemeasurable (measurable_of_countable _).aestronglyMeasurable]
    rfl
  rw [eq]
  refine le_trans (integral_mono (table_integrable _ _) (table_integrable _ _) e) ?_
  rw [integral_add (table_integrable _ _) (table_integrable _ _),
    integral_add (integrable_const _) (table_integrable _ _),integral_const_mul,integral_const_mul,
    hm,hv,integral_const,probReal_univ,one_smul,mul_zero,add_zero,add_comm]
  exact Real.add_one_le_exp _
end

section
variable {S Ω : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
    [MeasurableSpace Ω] {N : ℕ} [NeZero N]

/-- One tail of an average of independent observations. -/
theorem bernstein_average (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ν : Measure S) [IsProbabilityMeasure ν] (X : Fin N → Ω → S)
    (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ) (hl : ∀ i, μ.map (X i) = ν)
    (f : S → ℝ) {B v L : ℝ} (hb : 0 < B) (hL : 0 < L)
    (hf : ∀ s, |f s| ≤ B) (hm : (∫ s, f s ∂ν) = 0) (hv : (∫ s, (f s)^2 ∂ν) = v) :
    μ.real {ω | Real.sqrt (2*L/N) * Real.sqrt v + B * (2*L/(3*N)) ≤
      (∑ i, f (X i ω)) / N} ≤ Real.exp (-L) := by
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hv0 : 0 ≤ v := hv ▸ integral_nonneg fun _ => sq_nonneg _
  obtain ⟨t,ht,hd,hbudget⟩ := bernstein_tilt hn hv0 hb hL
  let Y := fun i ω => f (X i ω)
  let b := t^2 / (2-t*B) * v
  let D := Real.sqrt (2*L/N) * Real.sqrt v + B * (2*L/(3*N))
  have hY : iIndepFun Y μ :=
    hi.comp (fun _ => f) (fun _ => measurable_of_countable _)
  have hmeas (i) : Measurable (Y i) := (measurable_of_countable f).comp (hx i)
  have hmg (i) : mgf (Y i) μ t ≤ Real.exp b :=
    bernstein_mgf μ ν (X i) (hx i) (hl i) f hf hm hv ht hd
  have hint (i) : Integrable (fun ω => Real.exp (t * Y i ω)) μ :=
    integrable_exp_mul_of_le t B ht (hmeas i).aemeasurable
      (Filter.Eventually.of_forall fun ω => (le_abs_self _).trans (hf (X i ω)))
  have hc := measure_ge_le_exp_mul_mgf ((N:ℝ)*D) ht
    (hY.integrable_exp_mul_sum hmeas (s := univ) (fun i _ => hint i))
  refine le_trans (measureReal_mono ?_) (le_trans hc ?_)
  · intro ω hw
    change D ≤ (∑ i, Y i ω) / N at hw
    change (N:ℝ)*D ≤ (∑ i, Y i) ω
    rw [sum_apply,mul_comm]
    exact (le_div_iff₀ hn).mp hw
  · rw [hY.mgf_sum hmeas]
    refine le_trans (mul_le_mul_of_nonneg_left
      (prod_le_prod (fun i _ => mgf_nonneg) (fun i _ => hmg i)) (Real.exp_pos _).le) ?_
    rw [prod_const,card_univ,Fintype.card_fin,← Real.exp_nat_mul,← Real.exp_add]
    exact Real.exp_le_exp.mpr hbudget
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]

/-- Both signs and every row on one event, with possible dependence between rows. -/
theorem bernstein_rows (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (X : S × A → Fin N → Ω → S)
    (hx : ∀ x i, Measurable (X x i)) (hi : ∀ x, iIndepFun (X x) μ)
    (hl : ∀ x i, μ.map (X x i) = P x)
    (v : S → ℝ) {B L : ℝ} (hb : 0 < B) (hL : 0 < L)
    (hv : ∀ s, v s ∈ Set.Icc 0 B) :
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - (2 * Fintype.card S * (Fintype.card A:ℝ)) * Real.exp (-L) ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x, |rowShift P (sampledKernel X ω) v x| ≤
        Real.sqrt (2 * L / N) * Real.sqrt (rowVariance P v x) + B * (2 * L / (3*N)) := by
  let m (x) := ∫ s, v s ∂P x
  let z (x) (b : Bool) (s : S) := if b then v s - m x else -(v s - m x)
  let D (x) := Real.sqrt (2 * L / N) * Real.sqrt (rowVariance P v x) + B * (2 * L / (3*N))
  let bad := fun j : (S × A) × Bool =>
    {ω | D j.1 ≤ (∑ i, z j.1 j.2 (X j.1 i ω)) / N}
  have hm : MeasurableSet (⋃ j, bad j) := by
    apply MeasurableSet.iUnion
    intro j
    have hs : Measurable (fun ω => ∑ i, z j.1 j.2 (X j.1 i ω)) :=
      Finset.measurable_sum _ fun i _ => (measurable_of_countable (z j.1 j.2)).comp (hx _ i)
    exact measurableSet_le measurable_const (hs.div_const _)
  have htail (j) : μ.real (bad j) ≤ Real.exp (-L) := by
    obtain ⟨x,b⟩ := j
    refine bernstein_average μ (P x) (X x) (hx _) (hi _) (hl _) (z x b)
      (v := rowVariance P v x) hb hL ?_ ?_ ?_
    · intro s
      have h0 : 0 ≤ m x := integral_nonneg fun y => (hv y).1
      have h1 : m x ≤ B := by
        simpa [m] using integral_mono (table_integrable v (P x)) (integrable_const B)
          (fun y => (hv y).2)
      have h : |v s - m x| ≤ B := abs_le.mpr
        ⟨by linarith only [h1,(hv s).1],by linarith only [h0,(hv s).2]⟩
      cases b
      · change |-(v s-m x)| ≤ B
        rw [abs_neg]
        exact h
      · exact h
    · have h : (∫ s, v s - m x ∂P x) = 0 := by
        rw [integral_sub (table_integrable _ _) (integrable_const _),integral_const,
          probReal_univ,one_smul]
        exact sub_self _
      cases b
      · change (∫ s, -(v s - m x) ∂P x) = 0
        rw [integral_neg,h,neg_zero]
      · exact h
    · have h : (∫ s, (v s - m x)^2 ∂P x) = rowVariance P v x := by
        rw [centered_second _ _ (table_integrable _ _) (table_integrable _ _)]
        unfold m rowVariance
        ring
      cases b
      · change (∫ s, (-(v s - m x))^2 ∂P x) = _
        simp only [neg_sq,h]
      · exact h
  refine ⟨(⋃ j, bad j)ᶜ,hm.compl,?_,?_⟩
  · have ha := (measureReal_iUnion_fintype_le (μ := μ) bad).trans (sum_le_sum fun j _ => htail j)
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_bool] at ha
    push_cast at ha
    linarith only [ha,probReal_add_probReal_compl (μ := μ) hm]
  · intro ω hw x
    have e (b : Bool) : (∑ i, z x b (X x i ω)) / N ≤ D x :=
      le_of_not_ge fun h => hw (Set.mem_iUnion.mpr ⟨(x,b),h⟩)
    have h := e true
    have k := e false
    simp only [z,ite_true,Bool.false_eq_true,ite_false,sum_neg_distrib,neg_div] at h k
    have hn : (N:ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have he : (∑ i, (v (X x i ω)-m x)) / N = (∑ i, v (X x i ω))/N - m x := by
      rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,sub_div,
        mul_div_cancel_left₀ _ hn]
    rw [he] at h k
    change |m x - ∫ s, v s ∂empiricalRow (fun i => X x i ω)| ≤ D x
    rw [row_average,abs_le]
    constructor <;> linarith only [h,k]
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Kernel (S × A) S) [IsMarkovKernel P]
    (X : S × A → Fin N → Ω → S) (r : S × A → ℝ) (γ δ : ℝ)

/-- Lemma 2.10 for the fixed true optimal value. -/
theorem bernstein_results :
  Nonempty S → Nonempty A →
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < δ → δ < 1 →
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E, ∀ x,
    let L := Real.log (2 * Fintype.card S * Fintype.card A / δ)
    let v := topV P r γ
    |rowShift P (sampledKernel X ω) v x| ≤
      Real.sqrt (2 * L / N) * Real.sqrt (rowVariance P v x) +
      (1-γ)⁻¹ * (2 * L / (3*N)) := by
  intro hs ha hx hi hl hr hγ hlt hd hd'
  letI : Nonempty S := hs
  letI : Nonempty A := ha
  let a : ℝ := 2 * Fintype.card S * Fintype.card A
  let L := Real.log (a / δ)
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Fintype.card_pos (α := S)).ne' (Fintype.card_pos (α := A)).ne')
  have ha2 : 2 ≤ a := by unfold a; linarith only [hm]
  have hpos : 0 < a := by linarith
  have hL : 0 < L := Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  have hprob : a * Real.exp (-L) = δ := by
    unfold L
    rw [Real.exp_neg,Real.exp_log (by positivity)]
    field_simp
  have hb : 0 < (1-γ)⁻¹ := inv_pos.mpr (sub_pos.mpr hlt)
  obtain ⟨f,hf⟩ := optimal_rule P hr hγ hlt
  have hv (s) : topV P r γ s ∈ Set.Icc 0 ((1-γ)⁻¹) := by
    rw [← hf,deterministic_consistency P f hr hγ hlt s]
    exact actionValue_bounds P _ hr hγ hlt _
  obtain ⟨E,he,hp,h⟩ := bernstein_rows μ P X hx hi hl (topV P r γ) hb hL hv
  rw [hprob] at hp
  exact ⟨E,he,hp,h⟩
end

end BanditRLProof.DiscountedRL
