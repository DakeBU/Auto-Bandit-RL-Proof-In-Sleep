import BanditRLProof.RL.ChainValueClause
import BanditRLProof.RL.ChainExtension
import BanditRLProof.RL.ChainProfile
import BanditRLProof.RL.ChainDerivativeProfile
import BanditRLProof.RL.ChainThreshold
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Represent the three displayed entries by a genuine four-action policy and identify its initial return.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.DiscountedRL
open scoped ContDiff
noncomputable section
namespace BanditRLProof.PolicyGradient

def chainTableSet (H : ℕ) : Set (EuclideanSpace ℝ (Fin (H+2) × Fin 3)) :=
  {x | (∀ s i, x (s,i) ∈ Set.Ioo (0:ℝ) 1) ∧ ∀ s, ∑ i, x (s,i) ≤ 1}

def chainObjective (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) : ℝ :=
  chainExtension H x 0

theorem chain_table_strip (H : ℕ) :
    chainTableSet H ⊆ chainStrip H := by
  intro x hx i _
  exact hx.1 (chainIndex H i) 0

theorem chain_table_realized (H : ℕ) (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H) :
    ∃ π : Kernel (Fin (H+2)) (Fin 4), IsMarkovKernel π ∧
      ∀ s (i : Fin 3), (π s).real {i.castSucc} = x (s,i) := by
  exact chain_direct_exists H (fun s i => x (s,i)) hx.1 hx.2

theorem chain_table_return (H : ℕ) (h : 1 ≤ H)
    (P : Kernel (Fin (H+2) × Fin 4) (Fin (H+2))) [IsMarkovKernel P]
    (hP : ∀ t, P t = Measure.dirac (chainMove H t))
    (x : EuclideanSpace ℝ (Fin (H+2) × Fin 3)) (hx : x ∈ chainTableSet H)
    (π : Kernel (Fin (H+2)) (Fin 4)) [IsMarkovKernel π]
    (hm : ∀ s (i : Fin 3), (π s).real {i.castSucc} = x (s,i)) :
    chainObjective H x = stateValue P π
      (chainPayoff H (fun a : Fin 4 => if a = 0 then (1:ℝ) else 0)) (chainDiscount H) (chainIndex H 0) := by
  exact chain_extension_agrees H h x (chain_table_strip H hx) P hP π
    (fun i _ => hm (chainIndex H i) 0) 0 (by omega)

end BanditRLProof.PolicyGradient
