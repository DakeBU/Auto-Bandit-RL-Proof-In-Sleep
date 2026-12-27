import BanditRLProof.RL.BarrierOptimality
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 122–124.
The normalized comparator visitation has mass one. Summing the pointwise domination shows that the covered mismatch is at least one.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem mismatch_unit {S : Type*} [Fintype S] [Nonempty S] (m d : S → ℝ)
    (hm : ∀ u, 0 ≤ m u) (hd : ∀ u, 0 ≤ d u)
    (hms : ∑ u, m u = 1) (hds : ∑ u, d u = 1)
    (hc : ∀ u, m u = 0 → d u = 0) :
    1 ≤ stateMismatch m d := by
  have hM : 0 ≤ stateMismatch m d := by
    let u := Classical.arbitrary S
    exact (abs_nonneg (d u / m u)).trans
      (Finset.le_sup' (fun i => |d i / m i|) (Finset.mem_univ u))
  have h := (finite_mismatch m d hm hd hc _ hM).mp le_rfl
  have hsum := Finset.sum_le_sum (s := univ) (fun u _ => h u)
  rwa [← Finset.mul_sum, hms, hds, mul_one] at hsum

theorem occupancy_mismatch_unit {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (μ : Measure S) [IsProbabilityMeasure μ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (ρ : Measure S) [IsProbabilityMeasure ρ] (σ : Kernel S A) [IsMarkovKernel σ]
    (hcover : ∀ u, μ.real {u} = 0 → visits (planMass P γ ρ σ) u = 0) :
    1 ≤ stateMismatch (fun u => μ.real {u}) (visits (planMass P γ ρ σ)) := by
  have h := average_flow P σ hγ hlt ρ
  apply mismatch_unit _ _ (fun u => measureReal_nonneg)
    (fun u => Finset.sum_nonneg fun a _ => h.1.1 (u,a)) (by simp) _ hcover
  simpa only [visits, Fintype.sum_prod_type] using h.2.1

end BanditRLProof.PolicyGradient
