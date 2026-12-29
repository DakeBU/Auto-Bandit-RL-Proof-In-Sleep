import BanditRLProof.RL.ScalarDrift

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 5, auxiliary analysis for Theorem 5.5, pp. 67–68.
Apply the stopped-process estimate to the expected difference between a fixed comparator and the observed action.
-/

open MeasureTheory Filter Topology
noncomputable section
namespace BanditRLProof.RL.FixedPrior

def beforeSum {Ω : Type*} (b : ℝ) (r : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  rawBalance b (fun t => r t ω) i

def comparatorCost {Ω : Type*} (m a l h b y : ℝ) (r : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) : ℝ :=
  m*y-m*scalarAction a l h b (beforeSum b r i ω)

theorem raw_bound {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (b : ℝ) (hb : 0 < b) (n : ℕ) (r : ℕ → Ω → ℝ) (hz : ∀ i < n, ∀ᵐ ω ∂μ, |r i ω| ≤ 1)
    (i : ℕ) (hi : i ≤ n) :
    ∀ᵐ ω ∂μ, |beforeSum b r i ω| ≤ b+1 := by
  induction i with
  | zero =>
    exact Eventually.of_forall fun ω => by simp only [beforeSum,rawBalance,abs_zero]; linarith
  | succ i ih =>
    have h : i < n := hi
    filter_upwards [ih h.le,hz i h] with ω hu hv
    exact barrier_overshoot b (beforeSum b r i ω) (r i ω) hu hv

theorem comparator_integrable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m a l h b y : ℝ) (r : ℕ → Ω → ℝ)
    (hr : ∀ i, Measurable (r i)) (i : ℕ) :
    Integrable (comparatorCost m a l h b y r i) μ := by
  let S := beforeSum b r i
  have hm : Measurable S := balance_measurable b r hr i
  have hj := (choice_measurable a l h b).comp hm
  have hI : Integrable (fun ω => scalarAction a l h b (S ω)) μ := by
    refine (integrable_const (|a|+|l|+|h|)).mono' hj.aestronglyMeasurable ?_
    exact Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      unfold scalarAction
      split_ifs <;> linarith [abs_nonneg a,abs_nonneg l,abs_nonneg h]
  exact (integrable_const _).sub (hI.const_mul m)

theorem scalar_expected_cost {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (m a l h y b : ℝ) (n : ℕ)
    (hl : l ≤ y) (hh : y ≤ h) (ha : |y| ≤ |a|)
    (hal : |l| ≤ |a|) (hah : |h| ≤ |a|) (hb : 0 < b) (hu : |m*a| ≤ 1)
    (r : ℕ → Ω → ℝ) (hr : ∀ i, Measurable (r i))
    (hz : ∀ i < n, ∀ᵐ ω ∂μ, |r i ω| ≤ 1)
    (hm : ∀ i < n, observedMean μ m a l h b (beforeSum b r i) (r i)) :
    (∑ i ∈ Finset.range n, ∫ ω, comparatorCost m a l h b y r i ω ∂μ) ≤
      2*(b+1)+n*(2*|m*a| * Real.exp (-|m*a| * b)) := by
  obtain ⟨e,he,ho⟩ := orient_value m a
  let S := fun (i : ℕ) (ω : Ω) => e * beforeSum b r i ω
  let Z := fun (i : ℕ) (ω : Ω) => e * r i ω
  have hS (i : ℕ) : Measurable (S i) :=
    measurable_const.mul (balance_measurable b r hr i)
  have hs (i : ℕ) (hi : i ≤ n) : ∀ᵐ ω ∂μ, |S i ω| ≤ b+1 := by
    filter_upwards [raw_bound μ b hb n r hz i hi] with ω hh'
    simpa only [S,abs_mul,he,one_mul] using hh'
  have hI (i : ℕ) (hi : i ≤ n) : Integrable (S i) μ :=
    (integrable_const (b+1)).mono' (hS i).aestronglyMeasurable
      ((hs i hi).mono fun ω hω => by simpa only [Real.norm_eq_abs] using hω)
  have hE (i : ℕ) (hi : i ≤ n) : Integrable (fun ω => Real.exp (-|m*a| * S i ω)) μ := by
    have hme := hS i
    refine (integrable_const (Real.exp (|m*a| * (b+1)))).mono' (by fun_prop) ?_
    filter_upwards [hs i hi] with ω hω
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _),Real.exp_le_exp,neg_mul,← mul_neg]
    exact mul_le_mul_of_nonneg_left ((neg_le_abs _).trans hω) (abs_nonneg _)
  have hd (i : ℕ) (hi : i < n) :=
    projected_drift μ m a l h b e 0 (beforeSum b r i) (r i) he ho le_rfl (hm i hi)
  have hw (i : ℕ) (hi : i < n) :=
    projected_drift μ m a l h b e |m*a| (beforeSum b r i) (r i) he ho (abs_nonneg _) (hm i hi)
  refine stopped_risk μ n b |m*a| hb.le (abs_nonneg _) hu S Z (comparatorCost m a l h b y r)
    ?_ ?_ ?_ ?_ hI hE (fun i _ => comparator_integrable μ _ _ _ _ _ _ r hr i) ?_
    (fun i hi => (hw i hi).1) ?_ (fun i hi => (hw i hi).2)
  · exact Eventually.of_forall fun ω => by simp [S,beforeSum,rawBalance]
  · intro i hi
    filter_upwards [hz i hi] with ω hh'
    simpa [Z,abs_mul,he] using hh'
  · exact fun i _ => Eventually.of_forall fun ω =>
      reorient_step b (beforeSum b r i ω) (r i ω) e he
  · exact fun i _ => Eventually.of_forall fun ω =>
      choice_loss m a l h y b (beforeSum b r i ω) e hl hh ha hal hah hb he ho
  · intro i hi
    simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,S,Z] using (hd i hi).1
  · intro i hi
    simpa only [neg_zero,zero_mul,Real.exp_zero,one_mul,S,Z] using (hd i hi).2

end BanditRLProof.RL.FixedPrior
