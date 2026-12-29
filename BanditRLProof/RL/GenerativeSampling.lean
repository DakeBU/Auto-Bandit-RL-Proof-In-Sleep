import BanditRLProof.RL.ModelTransfer
import BanditRLProof.ConcentrationSubGaussian
import Mathlib.Probability.Distributions.Uniform

/-!
Agarwal et al., June 27, 2026.
Proposition 2.1, pp. 21–23. One event for all stationary policies, using the signed row deviations.
-/

open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace BanditRLProof.DiscountedRL

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]

/-- The empirical law is the image of a uniform sample index. -/
def empiricalRow (z : Fin N → S) : Measure S :=
  (PMF.uniformOfFintype (Fin N)).toMeasure.map z

def sampledKernel (X : S × A → Fin N → Ω → S) (ω : Ω) : Kernel (S × A) S :=
  ⟨fun x => empiricalRow (fun i => X x i ω), measurable_of_countable _⟩

instance sampled_markov (X : S × A → Fin N → Ω → S) (ω : Ω) :
    IsMarkovKernel (sampledKernel X ω) := by
  constructor
  intro x
  exact Measure.isProbabilityMeasure_map (measurable_of_countable (fun i => X x i ω)).aemeasurable

variable [Nonempty S] [Nonempty A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (X : S × A → Fin N → Ω → S)
    (r : S × A → ℝ) (γ ε δ : ℝ)
end

section
variable {S : Type*} [MeasurableSpace S] [Fintype S] [MeasurableSingletonClass S]
    {N : ℕ} [NeZero N]

instance empirical_probability (z : Fin N → S) : IsProbabilityMeasure (empiricalRow z) :=
  Measure.isProbabilityMeasure_map (measurable_of_countable z).aemeasurable

theorem row_average (z : Fin N → S) (f : S → ℝ) :
    (∫ s, f s ∂empiricalRow z) = (∑ i, f (z i)) / N := by
  let ν := (PMF.uniformOfFintype (Fin N)).toMeasure
  have hv (i : Fin N) : ν.real {i} = (N:ℝ)⁻¹ := by
    rw [Measure.real,PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
      PMF.uniformOfFintype_apply,Fintype.card_fin]
    simp
  rw [empiricalRow,integral_map (measurable_of_countable z).aemeasurable
    (measurable_of_countable f).aestronglyMeasurable,
    integral_fintype (table_integrable (fun i => f (z i)) ν)]
  simp_rw [hv,smul_eq_mul,← mul_sum,div_eq_inv_mul]

theorem row_fraction [DecidableEq S] (z : Fin N → S) (s : S) :
    (empiricalRow z).real {s} = (∑ i, if z i = s then (1:ℝ) else 0) / N := by
  rw [← integral_indicator_one (measurableSet_singleton s),row_average]
  simp [Set.indicator]

def bitSign (b : S → Bool) (s : S) : ℝ := if b s then 1 else -1

/-- Choose signs after seeing the row to recover the sum of absolute errors. -/
theorem row_witness (ν : Measure S) [IsProbabilityMeasure ν] (z : Fin N → S) :
    ∃ b : S → Bool, (∑ s, |ν.real {s} - (empiricalRow z).real {s}|) =
      (∑ i, bitSign b (z i)) / N - ∫ s, bitSign b s ∂ν := by
  classical
  let b := fun s => decide (ν.real {s} ≤ (empiricalRow z).real {s})
  refine ⟨b,?_⟩
  rw [← row_average,integral_fintype (table_integrable _ (empiricalRow z)),
    integral_fintype (table_integrable _ ν),← sum_sub_distrib]
  apply sum_congr rfl
  intro s _
  simp only [smul_eq_mul,bitSign,b,decide_eq_true_eq]
  split
  · rw [abs_of_nonpos (by linarith)]
    ring
  · rw [abs_of_nonneg (by linarith)]
    ring
end

section
variable {Ω S : Type*} [MeasurableSpace Ω] [MeasurableSpace S]
    [Fintype S] [MeasurableSingletonClass S] {N : ℕ} [NeZero N]

/-- A fixed signed statistic is bounded in the interval from minus one to one. -/
theorem upper_average (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure S)
    (X : Fin N → Ω → S) (hx : ∀ i, Measurable (X i)) (hi : iIndepFun X μ)
    (hl : ∀ i, μ.map (X i) = ν) (f : S → ℝ) (hf : ∀ s, f s ∈ Set.Icc (-1) 1)
    {D : ℝ} (hd : 0 ≤ D) :
    μ.real {ω | D ≤ (∑ i, f (X i ω)) / N - ∫ s, f s ∂ν} ≤
      Real.exp (-(N:ℝ) * D^2 / 2) := by
  let m := ∫ s, f s ∂ν
  let Y := fun i ω => f (X i ω) - m
  have hm := measurable_of_countable f
  have hy : iIndepFun Y μ :=
    hi.comp (fun _ s => f s - m) (fun _ => hm.sub measurable_const)
  have hg (i) : HasSubgaussianMGF (Y i) 1 μ := by
    have hmean : (∫ ω, f (X i ω) ∂μ) = m := by
      unfold m
      rw [← hl i,integral_map (hx i).aemeasurable hm.aestronglyMeasurable]
    have hb := BanditRLProof.Concentration.boundedCentered_hasSubgaussianMGF_of_mem_Icc_integral_eq
      μ (hm.comp (hx i)).aemeasurable (Filter.Eventually.of_forall fun ω => hf (X i ω)) hmean
    have hone : BanditRLProof.Concentration.intervalVarianceProxy (-1) 1 = 1 := by
      ext
      norm_num [BanditRLProof.Concentration.intervalVarianceProxy,Real.norm_eq_abs]
    rw [hone] at hb
    exact hb
  have hn : 0 < (N:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne N)
  have hs := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hy
    (s := univ) (c := fun _ => 1) (fun i _ => hg i) (mul_nonneg hn.le hd)
  refine le_trans (measureReal_mono ?_) (le_trans hs ?_)
  · intro ω hw
    change D ≤ (∑ i, f (X i ω)) / N - m at hw
    change (N:ℝ) * D ≤ ∑ i, (f (X i ω) - m)
    rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
    have ha := (le_div_iff₀ hn).mp (le_sub_iff_add_le.mp hw)
    linarith
  · apply le_of_eq
    congr 1
    simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,mul_one]
    push_cast
    field_simp
end

section
/-- Pay for every row and for all sign vectors with the same constant two. -/
theorem sign_budget {d : ℕ} {m n δ D : ℝ} (hd : 1 ≤ d) (hm : 1 ≤ m)
    (hδ : 0 < δ) (hlt : δ < 1)
    (h : 2 * (d:ℝ) * Real.log (2 * m / δ) ≤ n * D^2) :
    m * 2^d * Real.exp (-n * D^2 / 2) ≤ δ := by
  have hmδ : 1 ≤ m / δ := (le_div_iff₀ hδ).mpr (by linarith)
  have hp : m / δ ≤ (m / δ)^d := by
    simpa only [pow_one] using pow_le_pow_right₀ hmδ hd
  have he : Real.exp (-n * D^2 / 2) ≤ ((2*m/δ)^d)⁻¹ := by
    rw [← Real.exp_log (show 0 < 2*m/δ by positivity),← Real.exp_nat_mul,← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  refine le_trans (mul_le_mul_of_nonneg_left he (by positivity)) ?_
  rw [← div_eq_mul_inv,div_le_iff₀ (by positivity),mul_div_assoc,mul_pow]
  have hh := mul_le_mul_of_nonneg_left hp (show 0 ≤ δ * 2^d by positivity)
  convert hh using 1
  · field_simp
  · ring
end

section
variable {Ω S A : Type*} [MeasurableSpace Ω] [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N]

/-- A finite union covers even the signs chosen after observing the sample. -/
theorem rows_event (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (X : S × A → Fin N → Ω → S)
    (hx : ∀ x i, Measurable (X x i)) (hi : ∀ x, iIndepFun (X x) μ)
    (hl : ∀ x i, μ.map (X x i) = P x) {D : ℝ} (hd : 0 ≤ D) :
    ∃ E : Set Ω, MeasurableSet E ∧
      1 - (Fintype.card S * (Fintype.card A:ℝ)) * 2^Fintype.card S *
        Real.exp (-(N:ℝ) * D^2 / 2) ≤ μ.real E ∧
      ∀ ω ∈ E, closeRows P (sampledKernel X ω) D := by
  classical
  let bad := fun j : (S × A) × (S → Bool) =>
    {ω | D ≤ (∑ i, bitSign j.2 (X j.1 i ω)) / N - ∫ s, bitSign j.2 s ∂P j.1}
  have hm : MeasurableSet (⋃ j, bad j) := by
    apply MeasurableSet.iUnion
    intro j
    have hs : Measurable (fun ω => ∑ i, bitSign j.2 (X j.1 i ω)) :=
      Finset.measurable_sum _ fun i _ => (measurable_of_countable (bitSign j.2)).comp (hx _ i)
    exact measurableSet_le measurable_const ((hs.div_const _).sub measurable_const)
  have hb (j) : μ.real (bad j) ≤ Real.exp (-(N:ℝ) * D^2 / 2) :=
    upper_average μ (P j.1) (X j.1) (hx _) (hi _) (hl _) (bitSign j.2)
      (fun s => by unfold bitSign; split <;> norm_num) hd
  refine ⟨(⋃ j, bad j)ᶜ,hm.compl,?_,?_⟩
  · have ha := (measureReal_iUnion_fintype_le (μ := μ) bad).trans (sum_le_sum fun j _ => hb j)
    rw [sum_const,card_univ,nsmul_eq_mul,Fintype.card_prod,Fintype.card_prod,
      Fintype.card_fun,Fintype.card_bool] at ha
    push_cast at ha
    linarith only [ha,probReal_add_probReal_compl (μ := μ) hm]
  · intro ω hw x
    obtain ⟨b,hb'⟩ := row_witness (P x) (fun i => X x i ω)
    change (∑ s, |(P x).real {s} - (empiricalRow (fun i => X x i ω)).real {s}|) ≤ D
    rw [hb']
    exact le_of_not_ge fun h => hw (Set.mem_iUnion.mpr ⟨(x,b),h⟩)
end

section
variable {S A Ω : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSpace Ω]
    [Fintype S] [Fintype A] [DecidableEq S] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    {N : ℕ} [NeZero N] [Nonempty S] [Nonempty A] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (X : S × A → Fin N → Ω → S)
    (r : S × A → ℝ) (γ ε δ : ℝ)

/-- Proposition 2.1. Only independence within a row is required. The policy may be selected after sampling. -/
theorem sample_results :
  (∀ x i, Measurable (X x i)) → (∀ x, iIndepFun (X x) μ) →
  (∀ x i, μ.map (X x i) = P x) →
  (∀ x, r x ∈ Set.Icc 0 1) → 0 ≤ γ → γ < 1 → 0 < ε → ε < 1/(1-γ) →
  0 < δ → δ < 1 →
  2 * (Fintype.card S : ℝ) * Real.log (2 * Fintype.card S * Fintype.card A / δ) /
    ((1-γ)^4 * ε^2) ≤ (N : ℝ) →
  (∀ ω x s, (sampledKernel X ω x).real {s} =
    (∑ i, if X x i ω = s then (1:ℝ) else 0) / N) ∧
  ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧ ∀ ω ∈ E,
    let H := sampledKernel X ω
    closeRows P H ((1-γ)^2 * ε) ∧
    (∀ (π : Kernel S A) [IsMarkovKernel π],
      ‖actionValue P π r γ - actionValue H π r γ‖ ≤ ε) ∧
    ‖topQ H r γ - topQ P r γ‖ ≤ ε ∧
    ∀ (π : Kernel S A) [IsMarkovKernel π], actionValue H π r γ = topQ H r γ →
      ‖actionValue P π r γ - topQ P r γ‖ ≤ 2 * ε := by
  intro hx hi hl hr hγ hlt he _ hδ hδ' hn
  have hs : 1 ≤ Fintype.card S := Fintype.card_pos
  have ha : 1 ≤ Fintype.card A := Fintype.card_pos
  have hm : 1 ≤ (Fintype.card S:ℝ) * Fintype.card A := by
    exact_mod_cast (one_le_mul_of_one_le_of_one_le hs ha)
  have hp := sub_pos.mpr hlt
  have hb := (div_le_iff₀ (by positivity : 0 < (1-γ)^4 * ε^2)).mp hn
  rw [mul_assoc (2:ℝ) (Fintype.card S) (Fintype.card A)] at hb
  have hbudget := sign_budget (n := N) (D := (1-γ)^2 * ε) hs hm hδ hδ' (by
    rw [mul_pow,← pow_mul]
    exact hb)
  obtain ⟨E,hE,hmass,hall⟩ := rows_event μ P X hx hi hl (D := (1-γ)^2 * ε) (by positivity)
  refine ⟨fun ω x s => row_fraction (fun i => X x i ω) s,E,hE,
    (sub_le_sub_left hbudget 1).trans hmass,?_⟩
  intro ω hω H
  exact ⟨hall ω hω,transfer_results P H r γ ε hr hγ hlt he.le (hall ω hω)⟩
end

end BanditRLProof.DiscountedRL
