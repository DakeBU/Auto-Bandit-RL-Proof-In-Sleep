import BanditRLProof.OnlineFairSign
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.1 and Appendix A.14, pp. 50–51.
Uniformly average functions of finite Boolean words. Insertion at an arbitrary coordinate splits a fair sign and preserves the integer lattice.
-/

open Finset BanditRL.OnlineBetting
noncomputable section
namespace BanditRL.OnlineLower

def cubeMean (n : ℕ) (f : (Fin n → Bool) → ℝ) : ℝ :=
  (∑ w, f w) / 2^n

def walkSum {n : ℕ} (w : Fin n → Bool) : ℝ :=
  ∑ i, signedOutcome (w i)

theorem cube_split (n : ℕ) (i : Fin (n+1)) (f : (Fin (n+1) → Bool) → ℝ) :
    cubeMean (n+1) f = cubeMean n (fun w =>
      (f (Fin.insertNth (α := fun _ => Bool) i true w) +
        f (Fin.insertNth (α := fun _ => Bool) i false w)) / 2) := by
  unfold cubeMean
  rw [← Equiv.sum_comp (Fin.insertNthEquiv (fun _ => Bool) i) f,Fintype.sum_prod_type,
    Fintype.sum_bool,← Finset.sum_div,Finset.sum_add_distrib,pow_succ]
  simp only [Fin.insertNthEquiv,Equiv.coe_fn_mk]
  ring

theorem walk_insert (n : ℕ) (i : Fin (n+1)) (b : Bool) (w : Fin n → Bool) :
    walkSum (Fin.insertNth (α := fun _ => Bool) i b w) = walkSum w + signedOutcome b := by
  unfold walkSum
  rw [Fin.sum_univ_succAbove _ i]
  simp [add_comm]

theorem walk_lattice (n : ℕ) (w : Fin n → Bool) :
    ∃ z : ℤ, walkSum w = (z:ℝ) := by
  refine ⟨∑ i, if w i then (1:ℤ) else -1,?_⟩
  simp [walkSum,signedOutcome]

end BanditRL.OnlineLower
