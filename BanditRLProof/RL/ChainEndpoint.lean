import BanditRLProof.RL.ChainBalance

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Distinguish the reward for choosing the first action at the terminal from a unit reward under every action.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_terminal_step (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] :
    (1-γ) * stateValue P π (chainPayoff H q) γ (chainIndex H (H+1)) =
      ∫ a, q a ∂(π (chainIndex H (H+1))) := by
  have he := chain_value_step H P hP q hq γ hg hl π (chainIndex H (H+1))
  have hr (a : Fin 4) : chainPayoff H q (chainIndex H (H+1),a) = q a := by
    simp [chainPayoff,chain_index_nat H (H+1) le_rfl]
  simp only [hr,chain_move_absorb] at he
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const,probReal_univ,
    one_smul] at he
  linarith

theorem chain_action_stream (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] :
    (1-γ) * stateValue P π (chainPayoff H (fun a => if a = 0 then 1 else 0)) γ
      (chainIndex H (H+1)) = (π (chainIndex H (H+1))).real {0} := by
  let q := fun a : Fin 4 => if a = 0 then (1:ℝ) else 0
  have hq (a : Fin 4) : q a ∈ Set.Icc (0:ℝ) 1 := by unfold q; split <;> simp
  rw [chain_terminal_step H P hP q hq γ hg hl π]
  simpa using chain_expected_split (π (chainIndex H (H+1))) 1 0

theorem chain_unit_stream (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (γ : ℝ) (hg : 0 ≤ γ) (hl : γ < 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] :
    (1-γ) * stateValue P π (chainPayoff H (fun _ => 1)) γ (chainIndex H (H+1)) = 1 := by
  rw [chain_terminal_step H P hP (fun _ => 1) (by simp) γ hg hl π]
  simp

end BanditRLProof.PolicyGradient
