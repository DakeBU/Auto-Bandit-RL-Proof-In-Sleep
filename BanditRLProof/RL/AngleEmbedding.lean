import BanditRLProof.RL.AngleSeedRate
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Embed pairs of trigonometric coordinates in the requested dimension.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def pairSlots (d : ℕ) :
    ((Fin (d/2) ⊕ Fin (d/2)) ⊕ Fin (d%2)) ≃ Fin d :=
  ((Equiv.sumCongr finSumFinEquiv (Equiv.refl (Fin (d%2)))).trans finSumFinEquiv).trans
    (finCongr (by omega))

def pairVector (d : ℕ) (a : Fin (d/2) → ℝ) (i : Fin d) : ℝ :=
  Sum.elim (Sum.elim (fun j => Real.cos (a j)) (fun j => Real.sin (a j)))
    (fun _ => 0) ((pairSlots d).symm i)

theorem pair_first (d : ℕ) (a : Fin (d/2) → ℝ) (j : Fin (d/2)) :
    pairVector d a (pairSlots d (.inl (.inl j))) = Real.cos (a j) := by
  simp [pairVector]

theorem pair_second (d : ℕ) (a : Fin (d/2) → ℝ) (j : Fin (d/2)) :
    pairVector d a (pairSlots d (.inl (.inr j))) = Real.sin (a j) := by
  simp [pairVector]

theorem pair_unused (d : ℕ) (a : Fin (d/2) → ℝ) (j : Fin (d%2)) :
    pairVector d a (pairSlots d (.inr j)) = 0 := by
  simp [pairVector]

theorem pair_vector_continuous (d : ℕ) : Continuous (pairVector d) := by
  apply continuous_pi
  intro i
  obtain ⟨j,rfl⟩ := (pairSlots d).surjective i
  rcases j with (j|j)|j
  · simp only [pair_first]
    exact Real.continuous_cos.comp (continuous_apply j)
  · simp only [pair_second]
    exact Real.continuous_sin.comp (continuous_apply j)
  · simp only [pair_unused]
    exact continuous_const

end BanditRLProof.RL.AngularLower
