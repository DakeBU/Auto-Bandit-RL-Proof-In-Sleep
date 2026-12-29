import BanditRLProof.RL.DiscountedOccupancy
import BanditRLProof.RL.OfflineFork
/-!
Agarwal et al., June 27, 2026, Assumption 4.1 (printed p. 54).
Project each marginal of a history-record chain to the current pair.
One common domination constant controls squared errors for every policy.
The alternative witness for Proposition 4.6 lacks this coverage.
-/

open MeasureTheory ProbabilityTheory
noncomputable section
namespace BanditRLProof.DiscountedRL.HistoryCoverage

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) (γ : ℝ)

/-- Initial joint record law with an empty past. -/
def start (π : Policy S A) : Measure (Record S A) := draw π [] ∘ₘ μ

/-- Project the time-t history marginal onto its current state and action. -/
def atDate (π : Policy S A) (t : ℕ) : Measure (S × A) :=
  (marginal (evolve P π) (start μ π) t).map Record.now

/-- Mix the pair marginals with normalized geometric weights starting at time zero. -/
def visits (π : Policy S A) : Measure (S × A) :=
  Measure.sum fun t : ℕ => ENNReal.ofReal ((1-γ) * γ^t) • atDate P μ π t

/-- One common bound on singleton probabilities for all history policies. -/
def covers (ν : Measure (S × A)) (C : ℝ) : Prop :=
  1 ≤ C ∧ ∀ (π : Policy S A) (x : S × A),
    (visits P μ γ π).real {x} ≤ C * ν.real {x}

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
  {γ : ℝ}

/-- Draw the state from the initial law, then draw the first action with no past. -/
theorem start_probability (π : Policy S A) : IsProbabilityMeasure (start μ π) := by
  unfold start
  infer_instance

/-- At any given time the projected state-action law has total mass one. -/
theorem date_probability (π : Policy S A) (t : ℕ) : IsProbabilityMeasure (atDate P μ π t) := by
  haveI := start_probability μ π
  exact Measure.isProbabilityMeasure_map (measurable_of_countable _).aemeasurable

/-- Geometric weights on projected history paths form a probability law. -/
theorem visits_probability (hγ : 0 < γ) (hlt : γ < 1) (π : Policy S A) :
    IsProbabilityMeasure (visits P μ γ π) := by
  haveI : ∀ t, IsProbabilityMeasure (atDate P μ π t) := date_probability P μ π
  constructor
  rw [visits, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (sub_nonneg.mpr hlt.le) (pow_nonneg hγ.le n))
    ((summable_geometric_of_lt_one hγ.le hlt).mul_left (1 - γ))]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hγ.le hlt, mul_inv_cancel₀ (sub_pos.mpr hlt).ne',
      ENNReal.ofReal_one]

/-- The normalized discounted occupancy formula for any set of pairs, including time zero. -/
theorem visits_formula :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ), 0 < γ → γ < 1 → ∀ π : Policy S A,
    IsProbabilityMeasure (visits P μ γ π) ∧
    ∀ D : Set (S × A), (visits P μ γ π).real D =
      (1-γ) * ∑' t : ℕ, γ^t * (atDate P μ π t).real D := by
  intro S A _ _ _ _ _ _ P _ μ _ γ hγ hlt π
  haveI : ∀ t, IsProbabilityMeasure (atDate P μ π t) := date_probability P μ π
  refine ⟨visits_probability P μ hγ hlt π,?_⟩
  intro D
  have hd : MeasurableSet D := D.to_countable.measurableSet
  have hs : Summable (fun t : ℕ => γ^t * (atDate P μ π t).real D) :=
    Summable.of_nonneg_of_le (fun n => mul_nonneg (pow_nonneg hγ.le n) measureReal_nonneg)
      (fun n => mul_le_of_le_one_right (pow_nonneg hγ.le n) measureReal_le_one)
      (summable_geometric_of_lt_one hγ.le hlt)
  rw [← tsum_mul_left, measureReal_def, visits, Measure.sum_apply _ hd]
  have hterm (n : ℕ) :
      (ENNReal.ofReal ((1 - γ) * γ ^ n) • atDate P μ π n) D =
        ENNReal.ofReal ((1 - γ) * (γ ^ n * (atDate P μ π n).real D)) := by
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul
      (mul_nonneg (sub_nonneg.mpr hlt.le) (pow_nonneg hγ.le n)), ofReal_measureReal]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sub_nonneg.mpr hlt.le)
    (mul_nonneg (pow_nonneg hγ.le n) measureReal_nonneg)) (hs.mul_left (1 - γ))]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (sub_nonneg.mpr hlt.le)
    (mul_nonneg (pow_nonneg hγ.le n) measureReal_nonneg))
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
  {γ : ℝ}

/-- State the ratio test with an explicit requirement on zero-probability pairs. -/
theorem ratio_iff :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (ν : Measure (S × A)) [IsProbabilityMeasure ν] (C : ℝ), 0 < γ → γ < 1 →
    (covers P μ γ ν C ↔ 1 ≤ C ∧ ∀ (π : Policy S A) (x : S × A),
      (ν {x} = 0 → visits P μ γ π {x} = 0) ∧
      (0 < ν.real {x} → (visits P μ γ π).real {x} / ν.real {x} ≤ C)) := by
  intro S A _ _ _ _ _ _ P _ μ _ γ ν _ C hγ hlt
  unfold covers
  apply and_congr_right
  intro _
  apply forall_congr'
  intro π
  haveI := visits_probability P μ hγ hlt π
  apply forall_congr'
  intro x
  constructor
  · intro h
    constructor
    · intro hz
      rw [← measureReal_eq_zero_iff]
      rw [(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr hz,mul_zero] at h
      exact le_antisymm h measureReal_nonneg
    · exact fun hx => (div_le_iff₀ hx).mpr h
  · rintro ⟨hz,hp⟩
    rcases measureReal_nonneg (μ := ν) (s := {x}) |>.eq_or_lt with h|h
    · have h0 := hz ((measureReal_eq_zero_iff (measure_ne_top _ _)).mp h.symm)
      rw [← h,mul_zero,(measureReal_eq_zero_iff (measure_ne_top _ _)).mpr h0]
    · exact (div_le_iff₀ h).mp (hp h)

/-- On countable spaces a bound on singletons gives domination on every event. -/
theorem singleton_domination {X : Type*} [MeasurableSpace X] [Countable X]
    [MeasurableSingletonClass X] {ρ ν : Measure X} (h : ∀ x : X, ρ {x} ≤ ν {x}) : ρ ≤ ν := by
  apply Measure.le_intro
  intro D hd _
  rw [← ρ.tsum_indicator_apply_singleton D hd,← ν.tsum_indicator_apply_singleton D hd]
  exact ENNReal.tsum_le_tsum fun x => by
    by_cases hx : x ∈ D
    · simpa only [Set.indicator_of_mem hx] using h x
    · simp only [Set.indicator_of_notMem hx,le_refl]

/-- Dominate the whole occupation measure by the scaled sampling measure. -/
theorem visits_le {ν : Measure (S × A)} [IsProbabilityMeasure ν] {C : ℝ}
    (hγ : 0 < γ) (hlt : γ < 1) (hc : covers P μ γ ν C) (π : Policy S A) :
    visits P μ γ π ≤ ENNReal.ofReal C • ν := by
  haveI := visits_probability P μ hγ hlt π
  apply singleton_domination
  intro x
  have h := ENNReal.ofReal_le_ofReal (hc.2 π x)
  rw [ofReal_measureReal,ENNReal.ofReal_mul (zero_le_one.trans hc.1),ofReal_measureReal] at h
  exact h

/-- Transfer any integrable squared error from the logging law to the policy. -/
theorem square_transfer :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
    (γ : ℝ) (ν : Measure (S × A)) [IsProbabilityMeasure ν] (C : ℝ), 0 < γ → γ < 1 →
    covers P μ γ ν C → ∀ (π : Policy S A) (f : S × A → ℝ),
    Integrable (fun x => f x ^ 2) ν →
    Integrable (fun x => f x ^ 2) (visits P μ γ π) ∧
    (∫ x, f x ^ 2 ∂visits P μ γ π) ≤ C * ∫ x, f x ^ 2 ∂ν := by
  intro S A _ _ _ _ _ _ P _ μ _ γ ν _ C hγ hlt hc π f hf
  have h := visits_le P μ hγ hlt hc π
  have hi := hf.smul_measure (ENNReal.ofReal_ne_top (r := C))
  refine ⟨hi.mono_measure h,?_⟩
  have hh := integral_mono_measure h (Filter.Eventually.of_forall fun x => sq_nonneg (f x)) hi
  rwa [integral_smul_measure,ENNReal.toReal_ofReal (zero_le_one.trans hc.1),smul_eq_mul] at hh
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S)
  {γ : ℝ}

/-- For a deterministic initial record recover the point-start occupancy from Chapter 1. -/
theorem point_occupancy (π : Policy S A) (z : Record S A) (h : start μ π = Measure.dirac z) :
    visits P μ γ π = (occupancy (evolve P π) γ z).map Record.now := by
  rw [occupancy,Measure.map_sum (measurable_of_countable _).aemeasurable]
  simp only [visits,atDate,h,Measure.map_smul]

omit [Fintype A] in
/-- With a fixed rule and initial state, the initial record has no past. -/
theorem point_start (s : S) (f : S → A) :
    start (Measure.dirac s) (fixedRule f) = Measure.dirac ⟨[],s,f s⟩ := by
  unfold start
  rw [Measure.dirac_bind (Kernel.measurable _)]
  change (Measure.dirac (f s)).map (fun a => (⟨[],s,a⟩ : Record S A)) = _
  rw [Measure.map_dirac]

/-- A fixed rule visits the chosen pair at date zero with probability one. -/
theorem point_date (s : S) (f : S → A) :
    atDate P (Measure.dirac s) (fixedRule f) 0 = Measure.dirac (s,f s) := by
  rw [atDate,marginal_zero,point_start,Measure.map_dirac]

/-- The time-zero term alone gives a lower bound on the mass of the first pair. -/
theorem first_mass (hγ : 0 < γ) (hlt : γ < 1) (s : S) (f : S → A) :
    1-γ ≤ (visits P (Measure.dirac s) γ (fixedRule f)).real {(s,f s)} := by
  haveI := visits_probability P (Measure.dirac s) hγ hlt (fixedRule f)
  rw [measureReal_def,← ENNReal.ofReal_le_iff_le_toReal (measure_ne_top _ _),
    visits,Measure.sum_apply _ (measurableSet_singleton _)]
  refine le_trans ?_ (ENNReal.le_tsum 0)
  simp only [pow_zero,mul_one,Measure.smul_apply,point_date,Measure.dirac_apply_of_mem
    (Set.mem_singleton _),smul_eq_mul,le_refl]

/-- The alternative witness for Proposition 4.6 violates Assumption 4.1 for every constant. -/
theorem fork_uncovered :
  ∀ γ : ℝ, 0 < γ → γ < 1 →
    1-γ ≤ (visits OfflineFork.transition (Measure.dirac 0) γ
      (fixedRule (fun _ => true))).real {(0,true)} ∧
    ¬ ∃ C : ℝ, covers OfflineFork.transition (Measure.dirac 0) γ OfflineFork.sampleLaw C := by
  intro γ hγ hlt
  have hm := first_mass OfflineFork.transition hγ hlt 0 (fun _ => true)
  refine ⟨hm,?_⟩
  rintro ⟨C,hc⟩
  have h := hm.trans (hc.2 (fixedRule (fun _ => true)) (0,true))
  rw [measureReal_def, (OfflineFork.identical_data 0).2.2.1,ENNReal.toReal_zero,mul_zero] at h
  exact (sub_pos.mpr hlt).not_ge h
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
  [Countable S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
  (P : Kernel (S × A) S) [IsMarkovKernel P] (μ : Measure S) [IsProbabilityMeasure μ]
  {γ : ℝ}

/-- A common positive mass floor for logged pairs supplies a sufficient constant. -/
theorem covers_of_floor {ν : Measure (S × A)} {C : ℝ} (hγ : 0 < γ) (hlt : γ < 1)
    (hc : 1 ≤ C) (hf : ∀ x, 1 ≤ C * ν.real {x}) : covers P μ γ ν C := by
  refine ⟨hc,fun π x => ?_⟩
  haveI := visits_probability P μ hγ hlt π
  exact measureReal_le_one.trans (hf x)

omit [IsProbabilityMeasure μ] in
/-- Testing just singleton errors already forces coverage. -/
theorem tests_force {ν : Measure (S × A)} [IsProbabilityMeasure ν] {C : ℝ}
    (hc : 1 ≤ C) (ht : ∀ (π : Policy S A) (f : S × A → ℝ),
      Integrable (fun x => f x ^ 2) ν →
      (∫ x, f x ^ 2 ∂visits P μ γ π) ≤ C * ∫ x, f x ^ 2 ∂ν) :
    covers P μ γ ν C := by
  refine ⟨hc,fun π x => ?_⟩
  let D : Set (S × A) := {x}
  have hd : MeasurableSet D := measurableSet_singleton x
  let f := D.indicator (1 : S × A → ℝ)
  have hs : (fun y => f y ^ 2) = D.indicator (1 : S × A → ℝ) := by
    funext y
    by_cases hy : y ∈ D <;> simp [f,hy]
  have hi : Integrable (fun y => f y ^ 2) ν := by
    rw [hs]
    exact (integrable_const (1:ℝ)).indicator hd
  have h := ht π f hi
  rw [hs,integral_indicator_one hd,integral_indicator_one hd] at h
  exact h

/-- Exact characterization for unrestricted square-integrable errors. -/
theorem square_iff {ν : Measure (S × A)} [IsProbabilityMeasure ν] {C : ℝ}
    (hγ : 0 < γ) (hlt : γ < 1) (hc : 1 ≤ C) :
    covers P μ γ ν C ↔ ∀ (π : Policy S A) (f : S × A → ℝ),
      Integrable (fun x => f x ^ 2) ν →
      (∫ x, f x ^ 2 ∂visits P μ γ π) ≤ C * ∫ x, f x ^ 2 ∂ν :=
  ⟨fun h π f hf => (square_transfer P μ γ ν C hγ hlt h π f hf).2,tests_force P μ hc⟩
end

end BanditRLProof.DiscountedRL.HistoryCoverage
