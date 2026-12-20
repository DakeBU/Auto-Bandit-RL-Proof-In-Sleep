import BanditRLProof.RL.StationaryValues
import BanditRLProof.RL.DiscountedResolvent
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure

/-!
Finite pair-transition matrices and Corollary 1.5, p. 5. The bounded-operator statement for countable state spaces lives in StationaryOccupancy.

Agarwal, Brantley, Jiang, Kakade and Sun, Reinforcement Learning: Theory and Algorithms,
27 June 2026 draft, Section 1.1.2.
-/

open Matrix MeasureTheory ProbabilityTheory

noncomputable section
namespace BanditRLProof.DiscountedRL

variable {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (π : Kernel S A) [IsMarkovKernel π]

def policyMatrix : Matrix (S × A) (S × A) ℝ :=
  Matrix.of fun x y => (P x).real {y.1} * (π y.1).real {y.2}

variable [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]

private theorem finite_average {X : Type*} [Fintype X] [MeasurableSpace X]
    [MeasurableSingletonClass X] (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ) :
    ∫ x, f x ∂μ = ∑ x, μ.real {x} * f x := by
  have hi : Integrable f μ := (SimpleFunc.ofFinite f).integrable_of_isFiniteMeasure
  simp only [integral_fintype hi, smul_eq_mul]

theorem policyMatrix_action (q : S × A → ℝ) (x : S × A) :
    (policyMatrix P π *ᵥ q) x = ∫ s, (∫ a, q (s,a) ∂(π s)) ∂(P x) := by
  simp only [mulVec, dotProduct, policyMatrix, Matrix.of_apply, Fintype.sum_prod_type,
    finite_average, Finset.mul_sum, mul_assoc]

variable [DecidableEq S] [DecidableEq A]

theorem policyMatrix_stochastic : policyMatrix P π ∈ rowStochastic ℝ (S × A) := by
  apply mem_rowStochastic.mpr
  refine ⟨fun x y => mul_nonneg measureReal_nonneg measureReal_nonneg, ?_⟩
  funext x
  rw [policyMatrix_action]
  simp

theorem stationary_resolvent {r : S × A → ℝ} {γ : ℝ}
    (hr : ∀ x, r x ∈ Set.Icc 0 1) (hγ : 0 ≤ γ) (hlt : γ < 1) :
    actionValue P π r γ = (1 - γ • policyMatrix P π)⁻¹ *ᵥ r := by
  apply (fixedPoint_iff_resolvent (policyMatrix_stochastic P π) hγ hlt _ _).mp
  obtain ⟨hv,hq⟩ := stationary_consistency P π hr hγ hlt
  funext x
  rw [hq x, Pi.add_apply, Pi.smul_apply, smul_eq_mul, policyMatrix_action]
  simp only [hv]

end BanditRLProof.DiscountedRL
