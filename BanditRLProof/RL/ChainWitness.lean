import BanditRLProof.RL.ChainEndpoint

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Construct the always-first-action comparison sequence and relate its initial value to the supremum over history-dependent policies.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_right_step (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (i : ℕ) (hi : i ≤ H) :
    let D := stateValue P (Kernel.deterministic (fun _ : Fin (H+2) => (0 : Fin 4)) (measurable_of_countable _))
      (chainPayoff H q) γ
    D (chainIndex H i) = γ * D (chainIndex H (i+1)) := by
  intro D
  let σ := Kernel.deterministic (fun _ : Fin (H+2) => (0:Fin 4)) (measurable_of_countable _)
  cases i with
  | zero => exact chain_initial_step H P hP q hq γ hg hl σ
  | succ j =>
    have he := chain_interior_step H P hP q hq γ hg hl σ j (by omega)
    simpa [σ,Kernel.deterministic_apply,Measure.real,D] using he

theorem chain_right_end (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (hone : q 0 = 1) :
    stateValue P (Kernel.deterministic (fun _ : Fin (H+2) => (0 : Fin 4)) (measurable_of_countable _))
      (chainPayoff H q) γ (chainIndex H (H+1)) = (1-γ)⁻¹ := by
  let σ := Kernel.deterministic (fun _ : Fin (H+2) => (0:Fin 4)) (measurable_of_countable _)
  have he := chain_terminal_step H P hP q hq γ hg hl σ
  have he' : (1-γ) * stateValue P σ (chainPayoff H q) γ (chainIndex H (H+1)) = 1 := by
    simpa [σ,Kernel.deterministic_apply,hone] using he
  exact (inv_eq_of_mul_eq_one_right he').symm

theorem chain_right_comparator (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (hone : q 0 = 1) :
    ∃ D : ℕ → ℝ, (∀ i ≤ H, D i = γ * D (i+1)) ∧ D (H+1) = (1-γ)⁻¹ ∧
      D 0 ≤ topV P (chainPayoff H q) γ (chainIndex H 0) := by
  let σ := Kernel.deterministic (fun _ : Fin (H+2) => (0:Fin 4)) (measurable_of_countable _)
  refine ⟨fun i => stateValue P σ (chainPayoff H q) γ (chainIndex H i), ?_, ?_, ?_⟩
  · exact fun i hi => chain_right_step H P hP q hq γ hg hl i hi
  · exact chain_right_end H P hP q hq γ hg hl hone
  · exact state_ceiling P σ γ hg hl _ (chain_payoff_range H q hq) _

end BanditRLProof.PolicyGradient
