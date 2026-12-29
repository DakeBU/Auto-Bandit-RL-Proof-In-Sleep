import BanditRLProof.RL.BoundedChain

/-!
The geometrically weighted trajectory marginals form a probability measure. Averaging an event indicator identifies the normalized inverse on that event.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open MeasureTheory ProbabilityTheory
open scoped ENNReal Ring

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {X : Type*} [MeasurableSpace X] (K : Kernel X X) [IsMarkovKernel K]

instance marginal_probability (μ : Measure X) [IsProbabilityMeasure μ] (n : ℕ) :
    IsProbabilityMeasure (marginal K μ n) :=
  Measure.isProbabilityMeasure_map (measurable_pi_apply n).aemeasurable

def occupancy (γ : ℝ) (x : X) : Measure X :=
  Measure.sum fun n : ℕ => ENNReal.ofReal ((1 - γ) * γ ^ n) • marginal K (Measure.dirac x) n

variable {γ : ℝ}

theorem occupancy_probability (hγ : 0 ≤ γ) (hlt : γ < 1) (x : X) :
    IsProbabilityMeasure (occupancy K γ x) := by
  constructor
  rw [occupancy, Measure.sum_apply _ MeasurableSet.univ]
  simp only [Measure.smul_apply, measure_univ, smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun n => mul_nonneg (sub_nonneg.mpr hlt.le) (pow_nonneg hγ n))
    ((summable_geometric_of_lt_one hγ hlt).mul_left (1 - γ))]
  rw [tsum_mul_left, tsum_geometric_of_lt_one hγ hlt, mul_inv_cancel₀ (sub_pos.mpr hlt).ne',
      ENNReal.ofReal_one]

omit [MeasurableSpace X] in
theorem eventPay_bounds (D : Set X) (z : X) :
    D.indicator (1 : X → ℝ) z ∈ Set.Icc 0 1 := by
  by_cases hz : z ∈ D <;> simp [hz]

theorem occupancy_real (hγ : 0 ≤ γ) (hlt : γ < 1) (x : X) {D : Set X} (hD : MeasurableSet D) :
    (occupancy K γ x).real D = (1 - γ) *
      ∑' n : ℕ, γ ^ n * (marginal K (Measure.dirac x) n).real D := by
  have hi := eventPay_bounds D
  have hs := (expected_hasSum K (Measure.dirac x) (measurable_one.indicator hD) hi hγ hlt).summable
  simp only [integral_indicator_one hD] at hs
  rw [← tsum_mul_left, measureReal_def, occupancy, Measure.sum_apply _ hD]
  have hterm (n : ℕ) :
      (ENNReal.ofReal ((1 - γ) * γ ^ n) • marginal K (Measure.dirac x) n) D =
        ENNReal.ofReal ((1 - γ) * (γ ^ n * (marginal K (Measure.dirac x) n).real D)) := by
    rw [Measure.smul_apply, smul_eq_mul, ← mul_assoc, ENNReal.ofReal_mul
      (mul_nonneg (sub_nonneg.mpr hlt.le) (pow_nonneg hγ n)), ofReal_measureReal]
  simp_rw [hterm]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => mul_nonneg (sub_nonneg.mpr hlt.le)
    (mul_nonneg (pow_nonneg hγ n) measureReal_nonneg)) (hs.mul_left (1 - γ))]
  exact ENNReal.toReal_ofReal (tsum_nonneg fun n => mul_nonneg (sub_nonneg.mpr hlt.le)
    (mul_nonneg (pow_nonneg hγ n) measureReal_nonneg))

variable [TopologicalSpace X] [DiscreteTopology X] [Countable X] [MeasurableSingletonClass X]

theorem normalized_inverse_event (hγ : 0 ≤ γ) (hlt : γ < 1) (x : X) (D : Set X) :
    (1 - γ) * (((1 - γ • averageOp K)⁻¹ʳ (boundedPay (eventPay_bounds D))) x) =
      (occupancy K γ x).real D := by
  have hd : MeasurableSet D := D.to_countable.measurableSet
  rw [← expected_resolvent K (eventPay_bounds D) hγ hlt, occupancy_real K hγ hlt x hd,
    ← (expected_hasSum K (Measure.dirac x) (measurable_one.indicator hd)
      (eventPay_bounds D) hγ hlt).tsum_eq]
  simp only [integral_indicator_one hd]

end BanditRLProof.DiscountedRL
