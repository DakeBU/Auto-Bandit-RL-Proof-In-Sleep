import BanditRLProof.RL.SoftmaxKernel
import BanditRLProof.RL.PolicyScore
import BanditRLProof.RL.ScoreReturn
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–121.
Equation (10.1). Initial mass supplies a lower bound on normalized visits. Centering advantage uses the same policy on both sides of the row identity.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem visit_lower {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    (1-γ) * μ.real {s} ≤ visits (planMass P γ μ π) s := by
  have h := (average_flow P π hγ hlt μ).1
  rw [h.2 s]
  exact le_add_of_nonneg_right (mul_nonneg hγ (sum_nonneg fun x _ =>
    mul_nonneg measureReal_nonneg (h.1 x)))

theorem visit_positive {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) (hs : 0 < μ.real {s}) :
    0 < visits (planMass P γ μ π) s := by
  exact (mul_pos (sub_pos.mpr hlt) hs).trans_le (visit_lower P π μ γ hγ hlt s)

theorem advantage_center {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (s : S) :
    (∑ a, (π s).real {a} * advantage P r γ π (s,a)) = 0 := by
  rw [row_difference P π γ hγ hlt r hr π s]
  simp

end BanditRLProof.PolicyGradient
