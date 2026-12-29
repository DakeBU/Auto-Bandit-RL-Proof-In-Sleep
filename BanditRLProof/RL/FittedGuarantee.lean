import BanditRLProof.RL.FiniteLS
import BanditRLProof.RL.FittedControl
/-!
Agarwal et al., June 27, 2026, Lemma 4.5 (printed p. 56).
The same batch can be used at every step. Intersect one event per
continuation, each already covering all minimizing ties by Lemma A.11.
This also gives a bound with no dependence on the iteration count.
-/

open MeasureTheory ProbabilityTheory
open BanditRLProof.FixedRegression (Batch)
open BanditRLProof.DiscountedRL.FittedControl
noncomputable section
namespace BanditRLProof.DiscountedRL.FittedGuarantee

section
variable {S A : Type*} {n : ℕ}

/-- Log the sampled pair, its deterministic reward and the sampled successor. -/
def logged (r : S × A → ℝ) (D : Fin n → (S × A) × S) : Batch S A n :=
  ⟨fun i => (D i).1,fun i => r (D i).1,fun i => (D i).2⟩

variable [MeasurableSpace S] [MeasurableSpace A] (P : Kernel (S × A) S)
    [IsMarkovKernel P] (ν : Measure (S × A)) [IsProbabilityMeasure ν]

/-- Independent copies of the input and conditional successor law. -/
def dataset (n : ℕ) : Measure (Fin n → (S × A) × S) :=
  FiniteLS.samples (ν ⊗ₘ P) n

end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) {γ : ℝ}
    (ν : Measure (S × A)) [IsProbabilityMeasure ν]
    {g : S × A → ℝ} {F : Finset (S × A → ℝ)}

/-- The fixed-continuation response has zero conditional residual against bounded input tests. -/
theorem residual_orthogonal (hγ : 0 < γ) (hlt : γ < 1)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hg : ∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹))
    (h : S × A → ℝ) (hb : ∃ K, ∀ x, |h x| ≤ K) :
    (∫ z, h z.1 * (label γ g (r z.1) z.2 - backup P r γ g z.1) ∂(ν ⊗ₘ P)) = 0 := by
  obtain ⟨K,hK⟩ := hb
  have H := label_mean P r γ g hγ hlt hr hg
  have hi : Integrable (fun z => h z.1 * (label γ g (r z.1) z.2 - backup P r γ g z.1))
      (ν ⊗ₘ P) := by
    apply Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable (K * (1-γ)⁻¹)
    filter_upwards with z
    rw [Real.norm_eq_abs,abs_mul]
    apply mul_le_mul (hK _) _ (abs_nonneg _) ((abs_nonneg _).trans (hK z.1))
    obtain ⟨ha,hb⟩ := (H z.1).1 z.2
    obtain ⟨hc,hd⟩ := (H z.1).2.2.2
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  rw [Measure.integral_compProd hi]
  have hz (x : S × A) : (∫ s, h x * (label γ g (r x) s - backup P r γ g x) ∂P x) = 0 := by
    rw [integral_const_mul,integral_sub (H x).2.1 (integrable_const _),
      (H x).2.2.1,integral_const,probReal_univ,one_smul,sub_self,mul_zero]
  simp only [hz,integral_zero]

/-- Each fixed continuation gives a regression problem with input law equal to the logging law. -/
theorem regression_row :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (ν : Measure (S × A)) [IsProbabilityMeasure ν] (g : S × A → ℝ),
    0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) →
    (∀ x, g x ∈ Set.Icc 0 ((1-γ)⁻¹)) →
    FiniteLS.regression (ν ⊗ₘ P) Prod.fst (fun z => label γ g (r z.1) z.2)
      (backup P r γ g) ((1-γ)⁻¹) ∧
    ∀ f : S × A → ℝ, FiniteLS.risk (ν ⊗ₘ P) Prod.fst (backup P r γ g) f =
      error P r γ ν g f := by
  intro S A _ _ _ _ _ _ _ P _ r γ ν _ g hγ hlt hr hg
  have H := label_mean P r γ g hγ hlt hr hg
  constructor
  · refine ⟨inv_pos.mpr (sub_pos.mpr hlt),measurable_fst,measurable_of_countable _,
      measurable_of_countable _,Filter.Eventually.of_forall (fun z => (H z.1).1 z.2),
      fun x => (H x).2.2.2,fun h _ hb => ?_⟩
    exact residual_orthogonal P r ν hγ hlt hr hg h hb
  · intro f
    have he : (ν ⊗ₘ P).map Prod.fst = ν := Measure.fst_compProd ν P
    rw [FiniteLS.marginal_risk _ measurable_fst (measurable_of_countable _)
      (measurable_of_countable _),he]
    rfl
end

section
/-- Use a common event for finitely many tests, without independence between tests. -/
theorem common_event {Ω ι : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : Finset ι) (hne : F.Nonempty) (δ : ℝ) (E : ι → Set Ω)
    (h : ∀ g ∈ F, MeasurableSet (E g) ∧ 1-δ/(F.card : ℝ) ≤ μ.real (E g)) :
    ∃ G : Set Ω, MeasurableSet G ∧ 1-δ ≤ μ.real G ∧ ∀ D ∈ G, ∀ g ∈ F, D ∈ E g := by
  let U := ⋃ g ∈ F, (E g)ᶜ
  have hu : MeasurableSet U := F.measurableSet_biUnion fun g hg => (h g hg).1.compl
  have hp : 0 < (F.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  refine ⟨Uᶜ,hu.compl,?_,?_⟩
  · rw [probReal_compl_eq_one_sub hu]
    apply sub_le_sub_left
    calc
      _ ≤ ∑ g ∈ F, μ.real (E g)ᶜ := measureReal_biUnion_finset_le F (fun g => (E g)ᶜ)
      _ ≤ ∑ _g ∈ F, δ/(F.card : ℝ) := by
        apply Finset.sum_le_sum
        intro g hg
        rw [probReal_compl_eq_one_sub (h g hg).1]
        linarith [(h g hg).2]
      _ = δ := by rw [Finset.sum_const,nsmul_eq_mul,mul_div_cancel₀ δ hp.ne']
  · intro D hd g hg
    by_contra hx
    exact hd (Set.mem_iUnion₂.mpr ⟨g,hg,hx⟩)

/-- The per-continuation confidence allocation and its logarithm. -/
theorem allocate {N : ℕ} {δ : ℝ} (hn : 0 < N) (hp : 0 < δ) (hlt : δ < 1) :
    0 < δ/(N:ℝ) ∧ δ/(N:ℝ) < 1 ∧
      Real.log (2 * (N:ℝ) / (δ/(N:ℝ))) = Real.log (2 * (N:ℝ)^2 / δ) := by
  have h1 : 1 ≤ (N:ℝ) := by exact_mod_cast hn
  have hN : 0 < (N:ℝ) := by positivity
  refine ⟨by positivity,(div_lt_one hN).mpr (hlt.trans_le h1),?_⟩
  congr 1
  field_simp
end

section
variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) {γ : ℝ}
    (ν : Measure (S × A)) [IsProbabilityMeasure ν]
    {g : S × A → ℝ} {F : Finset (S × A → ℝ)}

/-- Empirical minimizers for one continuation, tested against a common population threshold. -/
def passes (γ : ℝ) (F : Finset (S × A → ℝ)) (g : S × A → ℝ) (n : ℕ) (b : ℝ) :
    Set (Fin n → (S × A) × S) :=
  {D | ∀ f ∈ F, (∀ u ∈ F, empirical γ (logged r D) g f ≤ empirical γ (logged r D) g u) →
    error P r γ ν g f ≤ b}

/-- The regression score for a fixed continuation is exactly the fitted Q loss. -/
theorem score_eq {S A : Type*} (r : S × A → ℝ) (γ : ℝ) (g f : S × A → ℝ)
    {n : ℕ} (D : Fin n → (S × A) × S) :
    FiniteLS.sumLoss Prod.fst (fun z => label γ g (r z.1) z.2) D f =
      empirical γ (logged r D) g f := rfl

omit [IsMarkovKernel P] [IsProbabilityMeasure ν] [Nonempty A] in
/-- Testing all minimizing ties against one threshold gives a measurable event. -/
theorem passes_measurable (γ : ℝ) (F : Finset (S × A → ℝ)) (g : S × A → ℝ)
    (n : ℕ) (b : ℝ) : MeasurableSet (passes P r ν γ F g n b) :=
  FiniteLS.success_measurable (x := Prod.fst) (y := fun z => label γ g (r z.1) z.2)
    (F := F) n measurable_fst (measurable_of_countable _) (fun _ _ => measurable_of_countable _)
    (fun f => error P r γ ν g f ≤ b)

/-- Apply the regression guarantee for one fixed member, with all empirical minimizers retained. -/
theorem fixed_bound {n : ℕ} {δ : ℝ} (hγ : 0 < γ) (hlt : γ < 1)
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hne : F.Nonempty)
    (hf : ∀ f ∈ F, ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) (hg : g ∈ F)
    (hn : 0 < n) (hp : 0 < δ) (hd : δ < 1) :
    1-δ ≤ (dataset P ν n).real (passes P r ν γ F g n
      (20 * ((1-γ)⁻¹)^2 * Real.log (2 * (F.card : ℝ) / δ) / n +
        3 * inherent P r γ ν F)) := by
  haveI : IsProbabilityMeasure (FiniteLS.samples (ν ⊗ₘ P) n) := by unfold FiniteLS.samples; infer_instance
  obtain ⟨hm,he⟩ := regression_row P r γ ν g hγ hlt hr (hf g hg)
  have hw := FiniteLS.erm_bound _ _ _ _ _ F n δ hm hne
    (fun f hh => ⟨measurable_of_countable _,hf f hh⟩) hn hp hd
  have hfun := funext he
  rw [hfun] at hw
  apply hw.trans
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro D hD f hmem hmin
  obtain ⟨_,_,_,hu⟩ := (inherent_bound P r γ ν F hγ hlt hr hne hf).2.1 g hg
  exact (hD f hmem hmin).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_left hu (by norm_num)))
end

section
/-- One probability event handles every continuation and every minimizing tie on the same data. -/
theorem uniform_bound :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (ν : Measure (S × A)) [IsProbabilityMeasure ν] (F : Finset (S × A → ℝ))
    (n : ℕ) (δ : ℝ), 0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) → F.Nonempty →
    (∀ f ∈ F, ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) → 0 < n → 0 < δ → δ < 1 →
    ∃ G : Set (Fin n → (S × A) × S), MeasurableSet G ∧ 1-δ ≤ (dataset P ν n).real G ∧
      ∀ D ∈ G, ∀ g ∈ F, ∀ f ∈ F,
      (∀ u ∈ F, empirical γ (logged r D) g f ≤ empirical γ (logged r D) g u) →
      error P r γ ν g f ≤
        20 * ((1-γ)⁻¹)^2 * Real.log (2 * (F.card : ℝ)^2 / δ) / n +
          3 * inherent P r γ ν F := by
  intro S A _ _ _ _ _ _ _ P _ r γ ν _ F n δ hγ hlt hr hne hf hn hp hd
  haveI : IsProbabilityMeasure (dataset P ν n) := by unfold dataset FiniteLS.samples; infer_instance
  obtain ⟨hp',hd',hl⟩ := allocate (Finset.card_pos.mpr hne) hp hd
  let b := 20 * ((1-γ)⁻¹)^2 * Real.log (2 * (F.card : ℝ)^2 / δ) / n +
    3 * inherent P r γ ν F
  refine common_event (dataset P ν n) F hne δ (fun g => passes P r ν γ F g n b) ?_
  intro g hg
  refine ⟨passes_measurable P r ν γ F g n b,?_⟩
  have h := fixed_bound P r ν hγ hlt hr hne hf hg hn hp' hd'
  rwa [hl] at h

/-- The logarithm for one event is no larger than the printed one for any positive horizon. -/
theorem horizon_log {N K : ℕ} {δ : ℝ} (hn : 0 < N) (hk : 0 < K) (hp : 0 < δ) :
    Real.log (2 * (N:ℝ)^2 / δ) ≤ Real.log (2 * (N:ℝ)^2 * K / δ) := by
  apply Real.log_le_log (by positivity)
  apply div_le_div_of_nonneg_right _ hp.le
  exact le_mul_of_one_le_right (by positivity) (by exact_mod_cast hk)

/-- Lemma 4.5. The event is common to every fitted path and every positive horizon. -/
theorem fitted_bound :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Countable S] [Fintype A] [Nonempty A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (r : S × A → ℝ) (γ : ℝ)
    (ν : Measure (S × A)) [IsProbabilityMeasure ν] (F : Finset (S × A → ℝ))
    (n : ℕ) (δ : ℝ), 0 < γ → γ < 1 → (∀ x, r x ∈ Set.Icc 0 1) → F.Nonempty →
    (∀ f ∈ F, ∀ x, f x ∈ Set.Icc 0 ((1-γ)⁻¹)) → 0 < n → 0 < δ → δ < 1 →
    ∃ G : Set (Fin n → (S × A) × S), MeasurableSet G ∧ 1-δ ≤ (dataset P ν n).real G ∧
      ∀ D ∈ G, ∀ q, fits γ F (logged r D) q → ∀ K : ℕ, 0 < K → ∀ t < K,
      error P r γ ν (q t) (q (t+1)) ≤
        20 * ((1-γ)⁻¹)^2 * Real.log (2 * (F.card : ℝ)^2 * K / δ) / n +
          3 * inherent P r γ ν F := by
  intro S A _ _ _ _ _ _ _ P _ r γ ν _ F n δ hγ hlt hr hne hf hn hp hd
  obtain ⟨G,hG,hpG,hs⟩ := uniform_bound P r γ ν F n δ hγ hlt hr hne hf hn hp hd
  refine ⟨G,hG,hpG,?_⟩
  intro D hD q hq K hk t _
  let R := fun g f => error P r γ ν g f ≤
    20 * ((1-γ)⁻¹)^2 * Real.log (2 * (F.card : ℝ)^2 / δ) / n +
      3 * inherent P r γ ν F
  have hu := uniform_to_sequence hq R (hs D hD) t
  refine hu.trans (add_le_add ?_ le_rfl)
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact mul_le_mul_of_nonneg_left (horizon_log (Finset.card_pos.mpr hne) hk hp) (by positivity)
end

end BanditRLProof.DiscountedRL.FittedGuarantee
