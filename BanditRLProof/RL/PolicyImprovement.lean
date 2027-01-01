import BanditRLProof.RL.StateEnvelope

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 5–6, 19, 121.
Average old advantages in new rows to improve all state values. Compare to the unrestricted optimum.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem state_gain {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (σ : Kernel S A) [IsMarkovKernel σ]
    (hgain : ∀ u, 0 ≤ ∑ a, (σ u).real {a} * advantage P r γ π (u,a)) (s : S) :
    stateValue P π r γ s ≤ stateValue P σ r γ s := by
  rw [← sub_nonneg, ← start_at_point s (stateValue P σ r γ),
    ← start_at_point s (stateValue P π r γ),
    stationary_difference P r γ (Measure.dirac s) σ hr hγ hlt π, Fintype.sum_prod_type]
  refine div_nonneg (sum_nonneg fun u _ => ?_) (sub_pos.mpr hlt).le
  simp only [discounted_factor P σ (Measure.dirac s) γ hγ hlt, mul_assoc, ← mul_sum]
  exact mul_nonneg (visit_interval P σ (Measure.dirac s) γ hγ hlt u).1 (hgain u)

theorem state_ceiling {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P] (π : Kernel S A) [IsMarkovKernel π]
    (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1) (s : S) :
    stateValue P π r γ s ≤ topV P r γ s := by
  have hd := average_flow P π hγ hlt (Measure.dirac s)
  have h := (hd.2.2 r hr).trans_le (dual_bound P hr hγ hlt hd.1)
  simpa only [start_at_point] using h

end BanditRLProof.PolicyGradient
