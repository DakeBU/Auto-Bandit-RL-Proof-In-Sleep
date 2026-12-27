import BanditRLProof.Algorithms.CausalOptimalAllocation
import BanditRLProof.RL.SoftmaxKernel
import Mathlib.Tactic

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Complete a row by subtraction and characterize exactly when the four entries form a probability distribution.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace BanditRLProof.PolicyGradient

def directRow (z : Fin 3 → ℝ) (a : Fin 4) : ℝ :=
  Fin.lastCases (1 - ∑ i, z i) z a

theorem direct_free (z : Fin 3 → ℝ) (i : Fin 3) :
    directRow z i.castSucc = z i := by
  simp [directRow]

theorem direct_residual (z : Fin 3 → ℝ) :
    directRow z (Fin.last 3) = 1 - ∑ i, z i := by
  rfl

theorem direct_sum (z : Fin 3 → ℝ) :
    ∑ a, directRow z a = 1 := by
  rw [Fin.sum_univ_castSucc, direct_residual]
  simp [direct_free]

theorem direct_valid (z : Fin 3 → ℝ) :
    directRow z ∈ stdSimplex ℝ (Fin 4) ↔
      (∀ i, 0 ≤ z i) ∧ ∑ i, z i ≤ 1 := by
  constructor
  · intro h
    refine ⟨fun i => ?_, ?_⟩
    · simpa [direct_free] using h.1 i.castSucc
    · have he := h.1 (Fin.last 3)
      rw [direct_residual] at he
      exact sub_nonneg.mp he
  · rintro ⟨hpos,hs⟩
    refine ⟨?_, direct_sum z⟩
    intro a
    refine Fin.lastCases ?_ (fun i => ?_) a
    · rw [direct_residual]
      exact sub_nonneg.mpr hs
    · rw [direct_free]
      exact hpos i

end BanditRLProof.PolicyGradient
