import BanditRLProof.RL.TableAscent
import BanditRLProof.RL.BarrierTuning
import BanditRLProof.RL.InitialOccupation
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 123–124.
The zero table gives a uniform policy. A discounted return ceiling handles every tolerance at or above that ceiling without a small-weight restriction.
-/

open MeasureTheory ProbabilityTheory Filter Topology Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem zero_table_uniform {S A : Type*} [Fintype A] [Nonempty A] (s : S) (a : A) :
    softmaxProbability ((0 : S → A → ℝ) s) a = 1 / (Fintype.card A : ℝ) := by
  simp [softmaxProbability, softmaxDenominator]

theorem optimal_return_ceiling {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (σ : Kernel S A) [IsMarkovKernel σ] (hopt : stateValue P σ r γ = topV P r γ) :
    primalCost ρ (topV P r γ) ≤ 1 / (1-γ) := by
  have h := average_flow P σ hγ hlt ρ
  rw [← hopt, h.2.2 r hr]
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr hlt).le
  refine le_trans ?_ h.2.1.le
  exact Finset.sum_le_sum fun x _ => mul_le_of_le_one_right (h.1.1 x) (hr x).2

theorem large_tolerance_gap {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype S] [Fintype A] [MeasurableSingletonClass S] [MeasurableSingletonClass A] [Nonempty S] [Nonempty A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (σ : Kernel S A) [IsMarkovKernel σ] (hopt : stateValue P σ r γ = topV P r γ)
    (ε : ℝ) (he : 1 / (1-γ) ≤ ε) (θ : S → A → ℝ) :
    primalCost ρ (topV P r γ) - logitReturn P ρ γ r θ ≤ ε := by
  have hv := optimal_return_ceiling P ρ γ hγ hlt r hr σ hopt
  exact (sub_le_self _ (logit_return_bounds P ρ γ hγ hlt r hr θ).1).trans (hv.trans he)

end BanditRLProof.PolicyGradient
