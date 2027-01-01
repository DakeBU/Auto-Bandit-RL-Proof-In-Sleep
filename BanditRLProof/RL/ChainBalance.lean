import BanditRLProof.RL.ChainRealization

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Derive the initial and interior equations for the infinite discounted return using the existing stationary consistency theorem.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_value_step (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] (s : Fin (H+2)) :
    stateValue P π (chainPayoff H q) γ s =
      ∫ a, chainPayoff H q (s,a) + γ * stateValue P π (chainPayoff H q) γ (chainMove H (s,a)) ∂(π s) := by
  obtain ⟨hstate,hact⟩ := stationary_consistency P π (chain_payoff_range H q hq) hg hl
  rw [hstate]
  apply integral_congr_ae
  filter_upwards with a
  rw [hact,hP,integral_dirac]

theorem chain_initial_step (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] :
    stateValue P π (chainPayoff H q) γ (chainIndex H 0) =
      γ * stateValue P π (chainPayoff H q) γ (chainIndex H 1) := by
  rw [chain_value_step H P hP q hq γ hg hl π]
  simp [chainPayoff,chain_index_nat H 0 (by omega),chain_move_start]

theorem chain_interior_step (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] (j : ℕ) (hj : j < H) :
    let V := stateValue P π (chainPayoff H q) γ
    let p := (π (chainIndex H (j+1))).real {0}
    V (chainIndex H (j+1)) =
      γ * (p * V (chainIndex H (j+2)) + (1-p) * V (chainIndex H j)) := by
  dsimp only
  rw [chain_value_step H P hP q hq γ hg hl π]
  let V := stateValue P π (chainPayoff H q) γ
  have hj' : j+1 ≠ H+1 := by omega
  simp only [chainPayoff, chain_index_nat H (j+1) (by omega), hj', if_false,zero_add,
    chain_move_middle H j hj]
  rw [integral_const_mul]
  congr 1
  convert chain_expected_split (π (chainIndex H (j+1))) (V (chainIndex H (j+2)))
    (V (chainIndex H j)) using 2
  funext a
  split <;> rfl

end BanditRLProof.PolicyGradient
