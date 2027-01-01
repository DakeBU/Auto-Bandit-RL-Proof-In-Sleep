import Mathlib.Analysis.Matrix.Normed
import Mathlib.Data.Sym.Card
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.Star.Module

/-!
Agarwal et al., June 27, 2026. Proof of Lemma A.15, p. 194. Count diagonal entries and one coordinate
per unordered pair of distinct indices in a real symmetric matrix.
-/

open Matrix

noncomputable section

namespace BanditRLProof.RL.Covering

theorem symmetric_dimension :
  ∀ d : ℕ, Module.finrank ℝ ↥(selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)) =
    d * (d + 1) / 2 := by
  intro d
  let M := selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ)
  let e : (Sym2 (Fin d) → ℝ) ≃ₗ[ℝ] ↥M :=
    { toFun := fun f => ⟨Matrix.of (fun i j => f s(i,j)), by
        apply Matrix.IsHermitian.ext
        intro i j
        simp only [Matrix.of_apply,star_trivial]
        exact congrArg f Sym2.eq_swap⟩
      invFun := fun A => Sym2.lift ⟨A.val,fun i j => by
        have h : A.val.IsHermitian := A.property
        exact h.apply j i⟩
      left_inv := fun f => by
        funext p
        induction p using Sym2.ind with
        | _ i j => rfl
      right_inv := fun A => by
        apply Subtype.ext
        ext i j
        rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  rw [← e.finrank_eq,Module.finrank_pi,Sym2.card,Fintype.card_fin,Nat.choose_two_right,
    Nat.add_sub_cancel,Nat.mul_comm]

end BanditRLProof.RL.Covering
