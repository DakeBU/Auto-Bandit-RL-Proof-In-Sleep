import BanditRLProof.RL.StationaryValues
import Mathlib.Topology.ContinuousMap.Bounded.Normed
import Mathlib.Analysis.Normed.Operator.NormedSpace

/-!
Countable chains on bounded real functions. The inverse below uses a convergent geometric series of operators. A finite full-rank argument alone cannot give surjectivity here.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open MeasureTheory ProbabilityTheory BoundedContinuousFunction
open scoped Ring

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {X : Type*} [MeasurableSpace X] [TopologicalSpace X] [DiscreteTopology X]
  [Countable X] [MeasurableSingletonClass X] (K : Kernel X X) [IsMarkovKernel K]

omit [DiscreteTopology X] in
private theorem bounded_integrable (f : X →ᵇ ℝ) (μ : Measure X) [IsProbabilityMeasure μ] :
    Integrable f μ :=
  Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable ‖f‖
    (Filter.Eventually.of_forall fun x => f.norm_coe_le_norm x)

omit [DiscreteTopology X] [Countable X] [MeasurableSingletonClass X] in
private theorem average_bound (f : X →ᵇ ℝ) (x : X) :
    ‖∫ y, f y ∂K x‖ ≤ ‖f‖ := by
  simpa using norm_integral_le_of_norm_le_const (μ := K x) (f := ⇑f)
    (Filter.Eventually.of_forall fun y => f.norm_coe_le_norm y)

private def averageLinear : (X →ᵇ ℝ) →ₗ[ℝ] (X →ᵇ ℝ) where
  toFun f := ofNormedAddCommGroupDiscrete (fun x => ∫ y, f y ∂K x) ‖f‖ (average_bound K f)
  map_add' f g := by
    ext x
    exact integral_add (bounded_integrable f (K x)) (bounded_integrable g (K x))
  map_smul' c f := by
    ext x
    exact integral_smul c (⇑f) (μ := K x)

def averageOp : (X →ᵇ ℝ) →L[ℝ] (X →ᵇ ℝ) :=
  (averageLinear K).mkContinuous 1 (by
    intro f
    rw [one_mul]
    exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (average_bound K f))

theorem averageOp_apply (f : X →ᵇ ℝ) (x : X) :
    averageOp K f x = ∫ y, f y ∂K x := rfl

theorem averageOp_norm_le : ‖averageOp K‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro f
  rw [one_mul]
  exact (BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (average_bound K f)

theorem discounted_average_unit {γ : ℝ} (hγ : 0 ≤ γ) (hlt : γ < 1) :
    IsUnit (1 - γ • averageOp K) := by
  refine isUnit_one_sub_of_norm_lt_one (x := γ • averageOp K) ?_
  refine lt_of_le_of_lt (ContinuousLinearMap.opNorm_le_bound _ hγ ?_) hlt
  intro f
  rw [ContinuousLinearMap.smul_apply, norm_smul, Real.norm_of_nonneg hγ]
  exact mul_le_mul_of_nonneg_left
    ((BoundedContinuousFunction.norm_le (norm_nonneg f)).2 (average_bound K f)) hγ

def boundedPay {r : X → ℝ} (hr : ∀ x, r x ∈ Set.Icc 0 1) : X →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete r 1 fun x => by
    rw [Real.norm_of_nonneg (hr x).1]
    exact (hr x).2

theorem expected_resolvent {r : X → ℝ} {γ : ℝ}
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) (x : X) :
    expected K (Measure.dirac x) r γ =
      ((1 - γ • averageOp K)⁻¹ʳ (boundedPay hr)) x := by
  let q : X →ᵇ ℝ := ofNormedAddCommGroupDiscrete
    (fun y => expected K (Measure.dirac y) r γ) ((1 - γ)⁻¹) (by
      intro y
      unfold expected
      have h (ω : ℕ → X) : ‖pathReturn r γ ω‖ ≤ (1 - γ)⁻¹ := by
        rw [Real.norm_of_nonneg (pathReturn_bounds hr hγ hlt ω).1]
        exact (pathReturn_bounds hr hγ hlt ω).2
      simpa using norm_integral_le_of_norm_le_const (μ := paths K (Measure.dirac y))
        (f := pathReturn r γ) (Filter.Eventually.of_forall h))
  have he : (1 - γ • averageOp K) q = boundedPay hr := by
    ext y
    change expected K (Measure.dirac y) r γ - γ * (∫ z, q z ∂K y) = r y
    have hd : K ∘ₘ Measure.dirac y = K y := Measure.dirac_bind K.measurable y
    rw [sub_eq_iff_eq_add, expected_step K _ (measurable_of_countable r) hr hγ hlt,
      integral_dirac, hd]
    have hi := pathReturn_integrable (measurable_of_countable r) hr hγ hlt (paths K (K y))
    change r y + γ * (∫ ω, pathReturn r γ ω ∂paths K (K y)) = _
    rw [paths_average K (K y) hi]
    rfl
  rw [← he, ← ContinuousLinearMap.mul_apply,
      Ring.inverse_mul_cancel _ (discounted_average_unit K hγ hlt)]
  rfl

end BanditRLProof.DiscountedRL
