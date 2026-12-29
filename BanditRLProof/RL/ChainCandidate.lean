import BanditRLProof.RL.ForwardChain
import BanditRLProof.RL.ChainWitness
import BanditRLProof.RL.DirectRecovery
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Bound the starting value of the actual stationary policy using a cap on its terminal value and the exact neighbor equations.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem chain_horizon_cost (H : ℕ) :
    (1-chainDiscount H)⁻¹ = (H:ℝ)+1 := by
  exact inv_eq_of_mul_eq_one_right (chain_discount_cost H)

theorem chain_candidate_cap (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π] (s : Fin (H+2)) :
    stateValue P π (chainPayoff H q) (chainDiscount H) s ∈ Set.Icc (0:ℝ) ((H:ℝ)+1) := by
  rw [← chain_horizon_cost H]
  exact state_interval P π _ (chain_discount_range H).1 (chain_discount_range H).2 _
    (chain_payoff_range H q hq) s

theorem chain_candidate_bound (H : ℕ) (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ x, P x = Measure.dirac (chainMove H x))
    (q : Fin 4 → ℝ) (hq : ∀ a, q a ∈ Set.Icc 0 1)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π]
    (hp : ∀ j < H, (π (chainIndex H (j+1))).real {0} ≤ 1/4) :
    stateValue P π (chainPayoff H q) (chainDiscount H) (chainIndex H 0) ≤ ((H:ℝ)+1)^2 / 3^H := by
  let p := fun i => (π (chainIndex H i)).real {(0:Fin 4)}
  let V := fun i => stateValue P π (chainPayoff H q) (chainDiscount H) (chainIndex H i)
  obtain ⟨hg,hl⟩ := chain_discount_range H
  apply chain_value_upper H p V
  · exact fun j hj => ⟨measureReal_nonneg,hp j hj⟩
  · exact chain_initial_step H P hP q hq _ hg hl π
  · exact fun j hj => chain_interior_step H P hP q hq _ hg hl π j hj
  · exact (chain_candidate_cap H P q hq π _).2

end BanditRLProof.PolicyGradient
