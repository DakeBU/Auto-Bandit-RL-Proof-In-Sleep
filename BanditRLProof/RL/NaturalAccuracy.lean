import BanditRLProof.RL.NaturalRate

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–128.
Derive the large-step bound and give an explicit sufficient integer count for a positive accuracy tolerance.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem natural_large_step {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η)
    (hstep : (1-γ)^2 * Real.log (Fintype.card A : ℝ) ≤ η) (T : ℕ) (hT : 1 ≤ T) :
    primalCost ρ (topV P r γ) - 2 / ((1-γ)^2 * T) ≤
      logitReturn P ρ γ r (naturalIterate P ρ γ r η T) := by
  have hd := sub_pos.mpr hlt
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from hT)
  have h : Real.log (Fintype.card A : ℝ) / (η * T) ≤ 1 / ((1-γ)^2 * T) := by
    apply (div_le_div_iff₀ (by positivity) (by positivity)).2
    rw [one_mul, ← mul_assoc, mul_comm _ ((1-γ)^2)]
    exact mul_le_mul_of_nonneg_right hstep ht.le
  have e := theorem_10_8 P ρ γ hγ hlt r hr η hη T hT
  rw [show (2:ℝ) = 1+1 by norm_num,add_div]
  linarith only [h,e]

theorem natural_tolerance {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η)
    (hstep : (1-γ)^2 * Real.log (Fintype.card A : ℝ) ≤ η)
    (ε : ℝ) (hε : 0 < ε) (T : ℕ) (hT : 2 / ((1-γ)^2 * ε) ≤ (T : ℝ)) :
    primalCost ρ (topV P r γ) - ε ≤ logitReturn P ρ γ r (naturalIterate P ρ γ r η T) := by
  have hd := sub_pos.mpr hlt
  have ht : 0 < (T : ℝ) := lt_of_lt_of_le (by positivity) hT
  have hp : 0 < T := by exact_mod_cast ht
  have h : 2 / ((1-γ)^2 * T) ≤ ε := by
    apply (div_le_iff₀ (by positivity)).2
    have h' := (div_le_iff₀ (by positivity)).1 hT
    convert h' using 1
    ring
  exact (sub_le_sub_left h _).trans (natural_large_step P ρ γ hγ hlt r hr η hη hstep T hp)

theorem natural_ceiling {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η)
    (hstep : (1-γ)^2 * Real.log (Fintype.card A : ℝ) ≤ η)
    (ε : ℝ) (hε : 0 < ε) :
    primalCost ρ (topV P r γ) - ε ≤
      logitReturn P ρ γ r (naturalIterate P ρ γ r η ⌈2 / ((1-γ)^2 * ε)⌉₊) := by
  exact natural_tolerance P ρ γ hγ hlt r hr η hη hstep ε hε _ (Nat.le_ceil _)

end BanditRLProof.PolicyGradient
