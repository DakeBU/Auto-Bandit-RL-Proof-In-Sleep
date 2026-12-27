import BanditRLProof.RL.NaturalPath

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 125–128.
Bound the last return against an arbitrary stationary comparator. Specialize to a greedy optimal policy to obtain both terms of Theorem 10.8.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL BanditRLProof.StochasticGradientBandit
open scoped InnerProductSpace
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem natural_comparator_rate {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (π : Kernel S A) [IsMarkovKernel π]
    (T : ℕ) (hT : 1 ≤ T) :
    primalCost ρ (stateValue P π r γ) - logitReturn P ρ γ r (naturalIterate P ρ γ r η T) ≤
      Real.log (Fintype.card A : ℝ) / (η * T) + 1 / ((1-γ)^2 * T) := by
  let z := naturalIterate P ρ γ r η
  let g := fun t => primalCost ρ (stateValue P π r γ) - logitReturn P ρ γ r (z t)
  let f := fun t => comparatorBudget P ρ γ r η π (z t)
  have hg : Antitone g := fun _ _ hij =>
    sub_le_sub_left (natural_return_mono P ρ γ hγ hlt r hr η hη hij) _
  have hd : ∀ t, g t ≤ f t - f (t+1) := by
    intro t
    dsimp only [g, f, z]
    rw [natural_iterate_succ]
    exact natural_budget_drop P ρ γ hγ hlt r hr η hη π _
  have he := last_gap_budget g f hg hd T
  obtain ⟨hl,hu⟩ := comparator_budget_bounds P ρ γ hγ hlt r hr η hη π (z T)
  have ht : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T from hT)
  rw [← div_div, ← div_div, ← add_div]
  apply (le_div_iff₀ ht).2
  rw [mul_comm]
  exact he.trans ((sub_le_self (f 0) hl).trans hu)

theorem theorem_10_8 {S A : Type*} [Fintype S] [Fintype A] [Nonempty A]
    [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass S] [MeasurableSingletonClass A]
    (P : Kernel (S × A) S) [IsMarkovKernel P]
    (ρ : Measure S) [IsProbabilityMeasure ρ] (γ : ℝ) (hγ : 0 ≤ γ) (hlt : γ < 1)
    (r : S × A → ℝ) (hr : ∀ x, r x ∈ Set.Icc 0 1)
    (η : ℝ) (hη : 0 < η) (T : ℕ) (hT : 1 ≤ T) :
    primalCost ρ (topV P r γ) - Real.log (Fintype.card A : ℝ) / (η * T) - 1 / ((1-γ)^2 * T) ≤
      logitReturn P ρ γ r (naturalIterate P ρ γ r η T) := by
  classical
  obtain ⟨f,hf⟩ := greedy_exists (topQ P r γ)
  let κ := Kernel.deterministic f (measurable_of_countable f)
  have h : stateValue P κ r γ = topV P r γ :=
    funext ((bounded_criterion P r γ hr hγ hlt ‹Nonempty A›).2.2 f hf).1
  have e := natural_comparator_rate P ρ γ hγ hlt r hr η hη κ T hT
  rw [h] at e
  linarith only [e]

end BanditRLProof.PolicyGradient
