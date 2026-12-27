import BanditRLProof.RL.PolicyImprovement
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Realize every point of the chain in a finite state type and spell out the transition of each of the four actions at both endpoints and in the interior.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRLProof.DiscountedRL
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainIndex (H i : ℕ) : Fin (H+2) :=
  ⟨min i (H+1), by omega⟩

def chainMove (H : ℕ) (x : (Fin (H+2) × Fin 4)) : Fin (H+2) :=
  if x.1.val = 0 then chainIndex H 1
  else if x.1.val = H+1 then x.1
  else if x.2 = 0 then chainIndex H (x.1.val + 1)
  else chainIndex H (x.1.val - 1)

theorem chain_index_nat (H i : ℕ) (hi : i ≤ H+1) :
    (chainIndex H i).val = i := by
  exact min_eq_left hi

theorem chain_move_start (H : ℕ) (a : Fin 4) :
    chainMove H (chainIndex H 0,a) = chainIndex H 1 := by
  simp [chainMove,chainIndex]

theorem chain_move_middle (H j : ℕ) (hj : j < H) (a : Fin 4) :
    chainMove H (chainIndex H (j+1),a) = if a = 0 then chainIndex H (j+2) else chainIndex H j := by
  simp [chainMove,chain_index_nat H (j+1) (by omega),hj.ne]

theorem chain_move_absorb (H : ℕ) (a : Fin 4) :
    chainMove H (chainIndex H (H+1),a) = chainIndex H (H+1) := by
  simp [chainMove, chain_index_nat H (H+1) le_rfl]

end BanditRLProof.PolicyGradient
