import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.SuccPred
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Orabona, arXiv 1912.13213v10, Lemma A.15, pp. 296–297. The printed derivative gives an antitone function
on the entire real line for every positive parameter.
-/

noncomputable section

namespace BanditRL.OnlineBinomial

/-- The real shift from the coefficient tail in Lemma A.15. -/
def tailShift (k n : ℝ) : ℝ :=
  (1/2) * Real.sqrt (4*k^2 - 4*k*n + (n+2)^2) - k - n/2 - 1

theorem shift_decrease :
  ∀ n : ℝ, 0 < n →
    Antitone (fun k : ℝ => tailShift k n) ∧
    ∀ k : ℝ, HasDerivAt (fun z => tailShift z n)
      ((2*k-n) / Real.sqrt (4*k^2 - 4*k*n + (n+2)^2) - 1) k := by
  intro n hn
  let r := fun k : ℝ => 4*k^2 - 4*k*n + (n+2)^2
  have hr (k : ℝ) : 0 < r k := by
    unfold r
    nlinarith [sq_nonneg (2*k-n)]
  have hd (k : ℝ) : HasDerivAt (fun z => tailShift z n)
      ((2*k-n) / Real.sqrt (r k) - 1) k := by
    have hi : HasDerivAt (fun x : ℝ => x) 1 k := hasDerivAt_id' k
    have h : HasDerivAt r (8*k - 4*n) k := by
      have hh := ((((hi.pow 2).const_mul 4).sub ((hi.const_mul 4).mul_const n)).add_const
        ((n+2)^2))
      convert hh using 1
      ring
    have hh := (((((h.sqrt (hr k).ne').const_mul (1/2)).sub hi).sub_const (n/2)).sub_const 1)
    convert hh using 1
    ring
  refine ⟨antitone_of_deriv_nonpos (fun k => (hd k).differentiableAt) ?_,hd⟩
  intro k
  rw [(hd k).deriv, sub_nonpos,div_le_one (Real.sqrt_pos.mpr (hr k))]
  apply Real.le_sqrt_of_sq_le
  unfold r
  nlinarith

end BanditRL.OnlineBinomial
