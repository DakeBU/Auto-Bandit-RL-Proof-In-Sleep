import BanditRLProof.RL.CenteredOccupation
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 9, pp. 112–113.
Supporting calculation for Theorem 9.4. The change in performance uses state visitation under the new policy and the action values of the reference policy.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL

noncomputable section
namespace BanditRLProof.PolicyGradient

theorem visit_interval {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1) (s : S) :
    visits (planMass P γ μ π) s ∈ Set.Icc 0 1 := by
  obtain ⟨h, hsum, _⟩ := average_flow P π hγ hlt μ
  let d := planMass P γ μ π
  have nn (u : S) : 0 ≤ visits d u := sum_nonneg fun a _ => h.1 (u,a)
  have total : ∑ u, visits d u = 1 := by
    rw [Fintype.sum_prod_type] at hsum
    exact hsum
  exact ⟨nn s, (single_le_sum (f := visits d) (fun u _ => nn u) (mem_univ s)).trans_eq total⟩

theorem row_difference {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (σ : Kernel S A) [IsMarkovKernel σ]
    (s : S) :
    (∑ a, (σ s).real {a} * advantage P r γ π (s,a)) =
      ∑ a, ((σ s).real {a} - (π s).real {a}) * actionValue P π r γ (s,a) := by
  have hs : ∑ a, (σ s).real {a} = 1 := by simp
  have he := (stationary_consistency P π hr hγ hlt).1 s
  rw [integral_fintype (table_integrable _ _)] at he
  simp only [smul_eq_mul] at he
  simp only [advantage, mul_sub, sub_mul, sum_sub_distrib, ← sum_mul, hs, one_mul, he]

theorem policy_increment {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (σ : Kernel S A) [IsMarkovKernel σ] :
    primalCost μ (stateValue P σ r γ) - primalCost μ (stateValue P π r γ) =
      (∑ x : S × A, visits (planMass P γ μ σ) x.1 *
        (((σ x.1).real {x.2} - (π x.1).real {x.2}) * actionValue P π r γ x)) / (1-γ) := by
  rw [stationary_difference P r γ μ σ hr hγ hlt π, Fintype.sum_prod_type, Fintype.sum_prod_type]
  congr 1
  apply sum_congr rfl
  intro s _
  simp only [discounted_factor P σ μ γ hγ hlt, mul_assoc, ← mul_sum]
  rw [row_difference P π γ hγ hlt r hr σ s]

end BanditRLProof.PolicyGradient
