import BanditRLProof.RL.BaselineCharges

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112-115.
Lemma 9.6. The discounted charges stop almost surely and have an integrable sum with mean one. Well-defined expectations alone do not justify exchanging the sum with the expectation.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.StochasticGradientBandit BanditRL.OnlineBetting
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem no_action_probability {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i))
    (F : Filtration ℕ mΩ) (hp : ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance)
    (hfair : ∀ i, μ.real {ω | c i ω = true} = 1/2)
    (hind : ∀ i, Indep (MeasurableSpace.comap (c i) inferInstance) (F i) μ) (n : ℕ) :
    μ.real {ω | ∀ i < n, c i ω = false} = ((1:ℝ)/2)^n := by
  let E : Set Ω := {ω | ∀ i < n, c i ω = false}
  have hE : MeasurableSet E := by
    have he : E = ⋂ i, ⋂ (_ : i < n), c i ⁻¹' {false} := by
      ext ω
      simp [E]
    rw [he]
    exact MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ =>
      hc i (measurableSet_singleton _)
  have hint : (∫ ω, ∑ t ∈ range n, charge c t ω ∂μ) = 0 := by
    have h := predictable_charge μ c hc F hp hfair hind
    rw [integral_finset_sum _ (fun t _ => (h t).2.1)]
    exact sum_eq_zero (fun t _ => (h t).2.2.2)
  have he (ω : Ω) : (∑ t ∈ range n, charge c t ω) =
      1 - (2:ℝ)^n * E.indicator 1 ω := by
    rw [prefix_charge]
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, if_pos (show ∀ i < n, c i ω = false from h)]
      simp
    · rw [Set.indicator_of_notMem h, if_neg (show ¬∀ i < n, c i ω = false from h)]
      simp
  simp_rw [he] at hint
  have hei : Integrable (E.indicator (1 : Ω → ℝ)) μ := (integrable_const _).indicator hE
  rw [integral_sub (integrable_const _) (hei.const_mul _),
    integral_const_mul, integral_indicator_one hE] at hint
  simp only [integral_const, probReal_univ, one_smul] at hint
  change μ.real E = _
  rw [div_pow, one_pow, eq_div_iff (by positivity)]
  linarith

theorem eventual_charge {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i))
    (F : Filtration ℕ mΩ) (hp : ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance)
    (hfair : ∀ i, μ.real {ω | c i ω = true} = 1/2)
    (hind : ∀ i, Indep (MeasurableSpace.comap (c i) inferInstance) (F i) μ) :
    ∀ᵐ ω ∂μ, (∀ᶠ t in atTop, charge c t ω = 0) ∧ HasSum (fun t => charge c t ω) 1 := by
  have ha : ∀ᵐ ω ∂μ, ∃ i, c i ω = true := by
    rw [ae_iff, ← measureReal_eq_zero_iff]
    refine le_antisymm ?_ measureReal_nonneg
    apply ge_of_tendsto (tendsto_pow_atTop_nhds_zero_of_lt_one
      (r := (1:ℝ)/2) (by norm_num) (by norm_num))
    refine Eventually.of_forall fun n => ?_
    rw [← no_action_probability μ c hc F hp hfair hind n]
    refine measureReal_mono ?_ (measure_ne_top _ _)
    intro ω h i _
    by_contra hf
    exact h ⟨i, Bool.eq_true_of_not_eq_false hf⟩
  filter_upwards [ha] with ω h
  obtain ⟨i, hi⟩ := h
  have hz (t : ℕ) (ht : i < t) : charge c t ω = 0 := by
    have he : ¬ ∀ j, past c t ω j = false := by
      intro h
      have hx : c i ω = false := h ⟨i,ht⟩
      simp [hi] at hx
    simp [charge, stakeBefore, he]
  refine ⟨eventually_atTop.mpr ⟨i+1,fun t ht => hz t ht⟩, ?_⟩
  have he : ¬ ∀ j < i+1, c j ω = false := by
    intro h
    simpa [hi] using h i (by omega)
  have hpref := prefix_charge c ω (i+1)
  rw [if_neg he, sub_zero] at hpref
  rw [← hpref]
  exact hasSum_sum_of_ne_finset_zero (fun t ht => hz t (by simp at ht; omega))

theorem baseline_witness {Ω : Type*} [mΩ : MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (c : ℕ → Ω → Bool) (hc : ∀ i, Measurable (c i))
    (F : Filtration ℕ mΩ) (hp : ∀ i, F i = MeasurableSpace.comap (past c i) inferInstance)
    (hfair : ∀ i, μ.real {ω | c i ω = true} = 1/2)
    (hind : ∀ i, Indep (MeasurableSpace.comap (c i) inferInstance) (F i) μ) :
    (∀ t, Measurable[F t] (fun ω => stakeBefore t (past c t ω)) ∧
      Integrable (charge c t) μ ∧ (∫ ω, charge c t ω ∂μ) = 0) ∧
    (∀ᵐ ω ∂μ, HasSum (fun t => charge c t ω) 1) ∧
    Integrable (fun ω => ∑' t, charge c t ω) μ ∧
    (∫ ω, ∑' t, charge c t ω ∂μ) = 1 ∧
    (∫ ω, ∑' t, -charge c t ω ∂μ) = -1 ∧
    ¬ Summable (fun t => ∫ ω, ‖charge c t ω‖ ∂μ) := by
  have h := predictable_charge μ c hc F hp hfair hind
  have hs : ∀ᵐ ω ∂μ, HasSum (fun t => charge c t ω) 1 :=
    (eventual_charge μ c hc F hp hfair hind).mono fun _ hω => hω.2
  have he : (fun ω => ∑' t, charge c t ω) =ᵐ[μ] fun _ => (1:ℝ) :=
    hs.mono fun _ hω => hω.tsum_eq
  have hv : (∫ ω, ∑' t, charge c t ω ∂μ) = 1 := by
    rw [integral_congr_ae he]
    simp
  refine ⟨fun t => ⟨(h t).1, (h t).2.1, (h t).2.2.2⟩, hs,
    (integrable_const _).congr he.symm, hv, ?_, ?_⟩
  · simp_rw [tsum_neg]
    rw [integral_neg, hv]
  · intro hsum
    have heq := integral_tsum_of_summable_integral_norm (fun i => (h i).2.1) hsum
    have hz (i : ℕ) := (h i).2.2.2
    simp_rw [hz] at heq
    rw [hv, tsum_zero] at heq
    exact zero_ne_one heq

end BanditRLProof.PolicyGradient
