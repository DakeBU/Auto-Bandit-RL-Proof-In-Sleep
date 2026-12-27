import BanditRLProof.RL.NaturalBudgetDrop

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–128.
Iterate the exact Moore–Penrose step from zero. Show monotonicity of returns and telescope a possibly signed gap to obtain the last iterate.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

def naturalIterate {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (t : ℕ) : S → A → ℝ :=
  (naturalStep P ρ γ r η)^[t] 0

theorem natural_iterate_zero {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) :
    naturalIterate P ρ γ r η 0 = 0 := by
  rfl

theorem natural_iterate_succ {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) (γ : ℝ) (r : S × A → ℝ) (η : ℝ) (t : ℕ) :
    naturalIterate P ρ γ r η (t+1) = naturalStep P ρ γ r η (naturalIterate P ρ γ r η t) := by
  exact Function.iterate_succ_apply' _ t 0

theorem natural_return_mono {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) :
    Monotone (fun t => logitReturn P ρ γ r (naturalIterate P ρ γ r η t)) := by
  classical
  apply monotone_nat_of_le_succ
  intro t
  dsimp only
  rw [natural_iterate_succ]
  exact natural_monotone P ρ γ hγ hlt r hr η hη _ ρ

theorem last_gap_budget (g f : ℕ → ℝ) (hg : Antitone g)
    (hd : ∀ t, g t ≤ f t - f (t+1)) (T : ℕ) :
    (T : ℝ) * g T ≤ f 0 - f T := by
  calc
    _ = ∑ _i ∈ Finset.range T, g T := by simp
    _ ≤ ∑ i ∈ Finset.range T, (f i - f (i+1)) :=
      sum_le_sum fun i hi => (hg (mem_range.mp hi).le).trans (hd i)
    _ = _ := Finset.sum_range_sub' f T

end BanditRLProof.PolicyGradient
