import BanditRLProof.RL.VisitConcentration
import BanditRLProof.RL.BoundedAverage
import BanditRLProof.RL.TabularOptimism
import BanditRLProof.RL.TabularCalendar

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-79.
Apply the two-sided bounded average inequality to a fixed function of a row prefix.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def valueRadius (H : ℕ) (L : ℝ) (n : ℕ) : ℝ :=
  H * Real.sqrt (L / (n:ℝ))

theorem stream_expectation {S : ℕ} (n : ℕ) (hn : 0 < n) (y : ℕ → Fin S) (v : Fin S → ℝ) :
    (∑ z, streamWeight y n z * v z) = (∑ i : Fin n, v (y i.val)) / n := by
  letI : NeZero n := ⟨hn.ne'⟩
  rw [← DiscountedRL.row_average (fun i : Fin n => y i.val) v, integral_fintype Integrable.of_finite]
  simp only [stream_fraction, smul_eq_mul]

theorem bounded_prefix_tail {S : ℕ} (n : ℕ) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin S)) (Y : ℕ → Ω → Fin S)
    (hm : ∀ i < n, Measurable (Y i))
    (hi : ProbabilityTheory.iIndepFun (fun i : Fin n => Y i.val) μ)
    (hp : ∀ i < n, μ.map (Y i) = ν)
    (v : Fin S → ℝ) (H : ℕ) (hH : 0 < H)
    (hv : ∀ z, v z ∈ Set.Icc 0 (H:ℝ)) (e : ℝ) (he : 0 < e) :
    μ.real {ω | e ≤ |(∑ z, streamWeight (fun i => Y i ω) n z * v z) - ∫ z, v z ∂ν|} ≤
      2 * Real.exp (-(2*(n:ℝ)*e^2)/(H:ℝ)^2) := by
  let Z := fun (i : Fin n) (ω : Ω) => v (Y i.val ω)
  have mv := measurable_of_countable v
  have zi : ProbabilityTheory.iIndepFun Z μ :=
    hi.comp (fun _ => v) (fun _ => mv)
  have ze (i : Fin n) : (∫ ω, Z i ω ∂μ) = ∫ z, v z ∂ν := by
    rw [← hp i i.isLt, integral_map (hm i i.isLt).aemeasurable mv.aestronglyMeasurable]
  have ht := (ScalarConcentration.average_tails μ n hn Z 0 H (∫ z, v z ∂ν)
    (by positivity) zi (fun i => (mv.comp (hm i i.isLt)).aemeasurable)
    (fun i => Filter.Eventually.of_forall fun ω => hv (Y i ω)) ze e he).1
    (by positivity)
  simp_rw [stream_expectation n hn]
  simpa only [Z, sub_zero] using ht.2.2

theorem fixed_value_budget {S A : ℕ} (H K : ℕ) (δ : ℝ) (n : ℕ) (hn : 0 < n)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    2 * Real.exp (-(2*(n:ℝ)*(valueRadius H (tabularLog S A H K δ) n)^2)/(H:ℝ)^2) ≤
      (δ/2) / ((S:ℝ)*A*H*K) := by
  let L := tabularLog S A H K δ
  have hl : 0 ≤ L := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans
    (tabular_log_range S A H K δ hS hA hH hK hd hu).1
  have he : -(2*(n:ℝ)*(valueRadius H L n)^2)/(H:ℝ)^2 = -(2*L) := by
    unfold valueRadius
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    field_simp
  have hb := Real.exp_le_exp.mpr (neg_le_neg (visit_log_split H K δ hS hA hH hK hd hu))
  rw [Real.exp_neg (Real.log _), Real.exp_log (by positivity)] at hb
  rw [he]
  refine (mul_le_mul_of_nonneg_left hb (by norm_num : (0:ℝ) ≤ 2)).trans_eq ?_
  field_simp

theorem fixed_value_event {S : ℕ} (n : ℕ) (hn : 0 < n) {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (ν : Measure (Fin S)) (Y : ℕ → Ω → Fin S)
    (hm : ∀ i < n, Measurable (Y i))
    (hi : ProbabilityTheory.iIndepFun (fun i : Fin n => Y i.val) μ)
    (hp : ∀ i < n, μ.map (Y i) = ν)
    (v : Fin S → ℝ) (H : ℕ) (hH : 0 < H)
    (hv : ∀ z, v z ∈ Set.Icc 0 (H:ℝ)) {A K : ℕ} (δ : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - (δ/2) / ((S:ℝ)*A*H*K) ≤ μ.real E ∧
      ∀ ω ∈ E, |(∑ z, streamWeight (fun i => Y i ω) n z * v z) - ∫ z, v z ∂ν| ≤ valueRadius H (tabularLog S A H K δ) n := by
  let e := valueRadius H (tabularLog S A H K δ) n
  have hl := (Real.log_pos (by norm_num : (1:ℝ) < 2)).trans_le
    (tabular_log_range S A H K δ hS hA hH hK hd hu).1
  have hb := (bounded_prefix_tail n hn μ ν Y hm hi hp v H hH hv e (by
    unfold e valueRadius
    positivity)).trans (fixed_value_budget H K δ n hn hS hA hH hK hd hu)
  let B := {ω | e ≤ |(∑ z, streamWeight (fun i => Y i ω) n z * v z) - ∫ z, v z ∂ν|}
  have hB : MeasurableSet B := by
    unfold B
    simp_rw [stream_expectation n hn]
    apply measurableSet_le measurable_const
    have hy (i : Fin n) : Measurable (fun ω => v (Y i.val ω)) :=
      (measurable_of_countable v).comp (hm i i.isLt)
    have hs : Measurable (fun ω => ∑ i : Fin n, v (Y i.val ω)) :=
      Finset.measurable_sum _ fun i _ => hy i
    exact ((hs.div_const _).sub_const _).abs
  refine ⟨Bᶜ,hB.compl,?_,fun _ hw => le_of_not_gt (fun h => hw h.le)⟩
  change μ.real B ≤ _ at hb
  linarith only [hb, probReal_add_probReal_compl (μ := μ) hB]

end BanditRLProof.RL.TabularExploration
