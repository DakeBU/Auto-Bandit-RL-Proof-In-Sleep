import BanditRLProof.RL.DirectRow

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 10, pp. 119–120.
Reconstruct the row uniquely from the three coordinates. Show that the strict coordinate inequalities alone do not ensure a nonnegative residual.
-/

open Finset MeasureTheory ProbabilityTheory
open BanditRLProof.Causal
noncomputable section
namespace BanditRLProof.PolicyGradient

theorem direct_unique (z : Fin 3 → ℝ) (p : Fin 4 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 4))
    (h : ∀ i : Fin 3, p i.castSucc = z i) :
    p = directRow z := by
  funext a
  refine Fin.lastCases ?_ (fun i => ?_) a
  · have he := hp.2
    rw [Fin.sum_univ_castSucc] at he
    simp only [h] at he
    rw [direct_residual]
    linarith
  · rw [direct_free, h]

theorem direct_recover (p : Fin 4 → ℝ) (hp : p ∈ stdSimplex ℝ (Fin 4)) :
    directRow (fun i : Fin 3 => p i.castSucc) = p := by
  exact (direct_unique _ p hp (fun _ => rfl)).symm

theorem direct_injective :
    Function.Injective directRow := by
  intro z w he
  funext i
  rw [← direct_free z i, ← direct_free w i, he]

theorem direct_small_counter :
    ∃ z : Fin 3 → ℝ, (∀ i, z i ∈ Set.Ioo (0:ℝ) 1) ∧ z 0 < 1/4 ∧
      directRow z ∉ stdSimplex ℝ (Fin 4) := by
  refine ⟨![1/8,1/2,1/2], ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> norm_num
  · norm_num
  · rw [direct_valid]
    norm_num [Fin.sum_univ_succ]

end BanditRLProof.PolicyGradient
