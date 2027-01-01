import BanditRLProof.RL.PlanningBackup
import BanditRLProof.RL.FittedIteration
/-!
Agarwal et al., June 27, 2026, Assumption 4.2 and Eq. (4.1), printed pp. 54-56.
Use a finite nonempty function class as in Theorem 4.3. The row mean
is for each fixed continuation. A simultaneous statement covering all
empirical minimizers can then be applied to a data-dependent sequence.
-/

open MeasureTheory ProbabilityTheory
open BanditRLProof.FixedRegression (Batch)
noncomputable section
namespace BanditRLProof.DiscountedRL.FittedControl

section
variable {S A : Type*} {n : ℕ}

/-- Observed reward plus the discounted maximum at the observed successor. -/
def label (γ : ℝ) (g : S × A → ℝ) (y : ℝ) (s : S) : ℝ :=
  y + γ * maxValue g s

/-- Unscaled squared loss on one fixed batch. -/
def empirical (γ : ℝ) (D : Batch S A n) (g f : S × A → ℝ) : ℝ :=
  ∑ i, (f (D.pair i) - label γ g (D.reward i) (D.next i)) ^ 2

/-- All iterates lie in the class and minimize the next loss on the same batch. -/
def fits (γ : ℝ) (F : Finset (S × A → ℝ)) (D : Batch S A n)
    (q : ℕ → S × A → ℝ) : Prop :=
  (∀ t, q t ∈ F) ∧ ∀ t, ∀ f ∈ F, empirical γ D (q t) (q (t+1)) ≤ empirical γ D (q t) f

variable [MeasurableSpace S] [MeasurableSpace A]
  (P : Kernel (S × A) S) (r : S × A → ℝ) (γ : ℝ)
  (ν : Measure (S × A)) (F : Finset (S × A → ℝ))

/-- Population squared residual of a candidate against the backup of a fixed input. -/
def error (g f : S × A → ℝ) : ℝ :=
  ∫ x, (f x - backup P r γ g x)^2 ∂ν

/-- Best squared residual for one input to the Bellman operator. -/
def bestError (g : S × A → ℝ) : ℝ :=
  sInf (error P r γ ν g '' (F : Set (S × A → ℝ)))

/-- Worst best residual under the population logging distribution. -/
def inherent : ℝ :=
  sSup (bestError P r γ ν F '' (F : Set (S × A → ℝ)))

end

section
/-- A finite nonempty action maximum stays in the same interval as the table. -/
theorem maximum_range {S A : Type*} [Fintype A] [Nonempty A] {B : ℝ}
    {g : S × A → ℝ} (hg : ∀ x, g x ∈ Set.Icc 0 B) (s : S) :
    maxValue g s ∈ Set.Icc 0 B := by
  obtain ⟨a⟩ := ‹Nonempty A›
  exact ⟨(hg (s,a)).1.trans (le_ciSup (Set.finite_range (fun i => g (s,i))).bddAbove a),
    ciSup_le (fun i => (hg (s,i)).2)⟩

/-- One sampled successor produces a bounded regression label. -/
theorem label_range {S A : Type*} [Fintype A] [Nonempty A] {γ y : ℝ}
    {g : S × A → ℝ} (hγ : 0 < γ) (hlt : γ < 1) (hy : y ∈ Set.Icc 0 1)
    (hg : ∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹)) (s : S) :
    label γ g y s ∈ Set.Icc 0 ((1-γ)⁻¹) := by
  have hm := maximum_range hg s
  refine ⟨add_nonneg hy.1 (mul_nonneg hγ.le hm.1),?_⟩
  refine (add_le_add hy.2 (mul_le_mul_of_nonneg_left hm.2 hγ.le)).trans ?_
  have he := mul_inv_cancel₀ (sub_pos.mpr hlt).ne'
  linarith

/-- For a fixed continuation, integrating the label against a transition row gives its backup. -/
theorem label_mean :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (g : S × A → ℝ), 0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) →
    (∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹)) → ∀ x,
    (∀ s, label γ g (r x) s ∈ Set.Icc 0 ((1-γ)⁻¹)) ∧
    Integrable (label γ g (r x)) (P x) ∧
    (∫ s, label γ g (r x) s ∂P x) = backup P r γ g x ∧
    backup P r γ g x ∈ Set.Icc 0 ((1-γ)⁻¹) := by
  intro S A _ _ _ _ _ _ _ P _ r γ g hγ hlt hr hg x
  have hb := label_range hγ hlt (hr x) hg
  have hi : Integrable (label γ g (r x)) (P x) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1-γ)⁻¹)
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (hb s).1]
    exact (hb s).2
  have hm : Integrable (maxValue g) (P x) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ((1-γ)⁻¹)
    filter_upwards with s
    rw [Real.norm_eq_abs,abs_of_nonneg (maximum_range hg s).1]
    exact (maximum_range hg s).2
  have he : (∫ s, label γ g (r x) s ∂P x) = backup P r γ g x := by
    unfold label backup
    rw [integral_add (integrable_const _) (hm.const_mul γ),integral_const_mul,
      integral_const,probReal_univ,one_smul]
  refine ⟨hb,hi,he,?_⟩
  rw [← he]
  refine ⟨integral_nonneg (fun s => (hb s).1),?_⟩
  simpa only [integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const ((1-γ)⁻¹)) (fun s => (hb s).2)
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) {γ : ℝ}
    (ν : Measure (S × A)) [IsProbabilityMeasure ν]
    {g f : S × A → ℝ}

/-- Two numbers in the same nonnegative bounded interval differ by at most its length. -/
theorem square_range {a b B : ℝ} (ha : a ∈ Set.Icc 0 B) (hb : b ∈ Set.Icc 0 B) :
    (a-b)^2 ≤ B^2 := by
  have h : |a-b| ≤ B := abs_le.mpr ⟨by linarith [ha.1,hb.2],by linarith [hb.1,ha.2]⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h 2

/-- The squared residual is integrable and bounded in expectation. -/
theorem error_control (hγ : 0 < γ) (hlt : γ < 1) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hg : ∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹)) (hf : ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) :
    Integrable (fun x => (f x - backup P r γ g x)^2) ν ∧
    error P r γ ν g f ∈ Set.Icc 0 (((1-γ)⁻¹)^2) := by
  have h (x : S × A) := square_range (hf x) (label_mean P r γ g hγ hlt hr hg x).2.2.2
  have hi : Integrable (fun x => (f x - backup P r γ g x)^2) ν := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (((1-γ)⁻¹)^2)
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _)]
    exact h x
  refine ⟨hi,integral_nonneg (fun x => sq_nonneg _),?_⟩
  simpa only [error,integral_const,probReal_univ,one_smul] using
    integral_mono hi (integrable_const (((1-γ)⁻¹)^2)) h

/-- Zero integrated squared error means equality on the sampling law up to null sets. -/
theorem zero_error (hγ : 0 < γ) (hlt : γ < 1) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (hg : ∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹)) (hf : ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) :
    error P r γ ν g f = 0 ↔ f =ᵐ[ν] backup P r γ g := by
  have hi := (error_control P r ν hγ hlt hr hg hf).1
  rw [error,integral_eq_zero_iff_of_nonneg_ae (Filter.Eventually.of_forall fun x => sq_nonneg _) hi]
  simp only [Filter.EventuallyEq,Pi.zero_apply,sq_eq_zero_iff,sub_eq_zero]
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) (r : S × A → ℝ) (γ : ℝ) (ν : Measure (S × A))
    (F : Finset (S × A → ℝ))

/-- A finite nonempty class contains an exact population minimizer for each target. -/
theorem best_attained (hne : F.Nonempty) (g : S × A → ℝ) :
    ∃ f ∈ F, error P r γ ν g f = bestError P r γ ν F g := by
  obtain ⟨f,hf,h⟩ := F.exists_min_image (error P r γ ν g) hne
  refine ⟨f,hf,?_⟩
  symm
  apply IsLeast.csInf_eq
  refine ⟨⟨f,hf,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

/-- An actual member realizes the largest best-approximation error. -/
theorem worst_attained (hne : F.Nonempty) :
    ∃ g ∈ F, bestError P r γ ν F g = inherent P r γ ν F := by
  obtain ⟨g,hg,h⟩ := F.exists_max_image (bestError P r γ ν F) hne
  refine ⟨g,hg,?_⟩
  symm
  apply IsGreatest.csSup_eq
  refine ⟨⟨g,hg,rfl⟩,?_⟩
  rintro _ ⟨u,hu,rfl⟩
  exact h u hu

/-- Attained max-min and its upper bound from the squared range. -/
theorem inherent_bound :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (ν : Measure (S × A)) [IsProbabilityMeasure ν] (F : Finset (S × A → ℝ)),
    0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) → F.Nonempty →
    (∀ f ∈ F, ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) →
    (∃ g ∈ F, bestError P r γ ν F g = inherent P r γ ν F) ∧
    (∀ g ∈ F, ∃ f ∈ F, error P r γ ν g f = bestError P r γ ν F g ∧
      bestError P r γ ν F g ≤ inherent P r γ ν F) ∧
    inherent P r γ ν F ∈ Set.Icc 0 (((1-γ)⁻¹)^2) := by
  intro S A _ _ _ _ _ _ _ P _ r γ ν _ F hγ hlt hr hne hb
  have hw := worst_attained P r γ ν F hne
  refine ⟨hw,?_,?_⟩
  · intro g hg
    obtain ⟨f,hf,he⟩ := best_attained P r γ ν F hne g
    refine ⟨f,hf,he,?_⟩
    exact le_csSup (F.finite_toSet.image (bestError P r γ ν F)).bddAbove ⟨g,hg,rfl⟩
  · obtain ⟨g,hg,he⟩ := hw
    obtain ⟨f,hf,hf'⟩ := best_attained P r γ ν F hne g
    rw [← he,← hf']
    exact (error_control P r ν hγ hlt hr (hb g hg) (hb f hf)).2

/-- Zero inherent error is precisely closure under the backup almost everywhere under the log law. -/
theorem closure_iff :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (ν : Measure (S × A)) [IsProbabilityMeasure ν] (F : Finset (S × A → ℝ)),
    0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) → F.Nonempty →
    (∀ f ∈ F, ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) →
    (inherent P r γ ν F = 0 ↔ ∀ g ∈ F, ∃ f ∈ F, f =ᵐ[ν] backup P r γ g) := by
  intro S A _ _ _ _ _ _ _ P _ r γ ν _ F hγ hlt hr hne hb
  obtain ⟨hw,hm,hrange⟩ := inherent_bound P r γ ν F hγ hlt hr hne hb
  constructor
  · intro h g hg
    obtain ⟨f,hf,he,hle⟩ := hm g hg
    refine ⟨f,hf,(zero_error P r ν hγ hlt hr (hb g hg) (hb f hf)).mp ?_⟩
    exact le_antisymm (he.le.trans (hle.trans h.le))
      (error_control P r ν hγ hlt hr (hb g hg) (hb f hf)).2.1
  · intro h
    obtain ⟨g,hg,he⟩ := hw
    obtain ⟨f,hf,ha⟩ := h g hg
    have hz := (zero_error P r ν hγ hlt hr (hb g hg) (hb f hf)).mpr ha
    refine le_antisymm ?_ hrange.1
    rw [← he,← hz]
    exact csInf_le (F.finite_toSet.image (error P r γ ν g)).bddBelow ⟨f,hf,rfl⟩
end

section
variable {S A : Type*} {n : ℕ}

/-- Every fitted step attains an empirical minimum, even for the empty batch. -/
theorem empirical_min (γ : ℝ) {F : Finset (S × A → ℝ)} (hF : F.Nonempty)
    (D : Batch S A n) (g : S × A → ℝ) :
    ∃ f ∈ F, ∀ u ∈ F, empirical γ D g f ≤ empirical γ D g u :=
  F.exists_min_image (empirical γ D g) hF

/-- Starting from the given member, reuse a single fixed batch at all iterations. -/
theorem fitted_sequence :
  ∀ {S A : Type*} [Fintype A] [Nonempty A] (n : ℕ) (γ : ℝ)
    (F : Finset (S × A → ℝ)) (D : Batch S A n) (q₀ : S × A → ℝ), q₀ ∈ F →
    ∃ (q : ℕ → S × A → ℝ) (π : ℕ → S → A), q 0 = q₀ ∧ fits γ F D q ∧
      ∀ k, greedyFor (q k) (π k) := by
  intro S A _ _ n γ F D q₀ h₀
  choose step hs ho using empirical_min γ (F := F) ⟨q₀,h₀⟩ D
  let q : ℕ → S × A → ℝ := Nat.rec q₀ (fun _ g => step g)
  choose π hπ using (fun k => greedy_exists (q k))
  refine ⟨q,π,rfl,⟨?_,fun t => ho (q t)⟩,hπ⟩
  rintro (_|k)
  · exact h₀
  · exact hs (q k)

/-- A guarantee simultaneous over all continuations and minimizers survives reuse of the batch. -/
theorem uniform_to_sequence {γ : ℝ} {F : Finset (S × A → ℝ)} {D : Batch S A n}
    {q : ℕ → S × A → ℝ} (hq : fits γ F D q)
    (R : (S × A → ℝ) → (S × A → ℝ) → Prop)
    (hu : ∀ g ∈ F, ∀ f ∈ F, (∀ u ∈ F, empirical γ D g f ≤ empirical γ D g u) → R g f)
    (t : ℕ) : R (q t) (q (t+1)) :=
  hu _ (hq.1 t) _ (hq.1 (t+1)) (hq.2 t)
end

end BanditRLProof.DiscountedRL.FittedControl
