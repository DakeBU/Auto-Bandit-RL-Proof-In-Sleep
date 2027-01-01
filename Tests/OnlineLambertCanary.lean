import BanditRLProof.OnlineLambert
import BanditRLProof.OnlineKTWealth

open BanditRL.OnlineConvex BanditRL.OnlineKT
open scoped NNReal
namespace Tests.OnlineLambert
noncomputable section

private theorem Wzero : lambertW 0 = 0 :=
  ((lambertW_spec 0).2 0 (by simp)).symm

example : fenchelConjugate (fun x : ℝ =>
    ((3 * Real.exp (x ^ 2 / (2 * 2)) : ℝ) : EReal)) 0 = ((-3 : ℝ) : EReal) := by
  simpa [Wzero] using (exp_square_conjugate 2 3 (by norm_num) (by norm_num) 0).1

-- The two signs of the same comparator produce identical nontrivial conjugate values.
private theorem value_at_unit_solution (y : ℝ) (hy : |y| = Real.exp (1/2)) :
    fenchelConjugate (fun x : ℝ => (Real.exp (x ^ 2 / 2) : EReal)) y = 0 := by
  have hy2 : y ^ 2 = Real.exp 1 := by
    rw [← sq_abs, hy, sq, ← Real.exp_add, add_halves]
  have hw : lambertW (Real.exp 1).toNNReal = 1 := by
    apply Eq.symm
    apply (lambertW_spec _).2
    simp [Real.coe_toNNReal _ (Real.exp_pos _).le]
  simpa [hy, hy2, hw] using (exp_square_conjugate 1 1 (by norm_num) (by norm_num) y).1

example : fenchelConjugate (fun x : ℝ => (Real.exp (x ^ 2 / 2) : EReal))
    (Real.exp (1/2)) = 0 :=
  value_at_unit_solution _ (abs_of_pos (Real.exp_pos _))

example : fenchelConjugate (fun x : ℝ => (Real.exp (x ^ 2 / 2) : EReal))
    (-Real.exp (1/2)) = 0 :=
  value_at_unit_solution _ (by rw [abs_neg, abs_of_pos (Real.exp_pos _)])

-- Downstream use of the exact conjugate at the KT scale. Evaluate the supremum
-- at the realized prefix as in the forward direction of Theorem 13.5.
example (ε : ℝ) (hε : 0 < ε) (c : ℕ → ℝ) (T : ℕ) (hT : 1 ≤ T)
    (hc : ∀ i < T, |c i| ≤ 1) (u : ℝ) :
    ε - ktWealth ε c T + u * ktPrefix c T ≤
      |u| * Real.sqrt (2 * (T : ℝ) * Real.log (1 + Real.exp 1 * |u| * (T : ℝ) / ε)) +
        ε - ε / (Real.exp 1 * Real.sqrt T) := by
  let n := (T : ℝ)
  let z := ktPrefix c T
  have hn : 0 < n := by unfold n; exact_mod_cast (show 0 < T by omega)
  let β := ε / (Real.exp 1 * Real.sqrt n)
  have hb : 0 < β := by unfold β; positivity
  have hw : β * Real.exp (z ^ 2 / (2 * n)) ≤ ktWealth ε c T := by
    obtain ⟨hp, h⟩ := ktWealth_two_step ε hε c T hT hc
    refine le_trans (le_of_eq ?_) (h.trans hp)
    rw [Real.exp_sub, Real.exp_sub, Real.exp_half, Real.exp_log hn]
    unfold β z n
    ring
  obtain ⟨he, h1, h2, h3⟩ := exp_square_conjugate n β hn hb u
  have hd : (inner ℝ u z : EReal) - ((β * Real.exp (z ^ 2 / (2 * n)) : ℝ) : EReal) ≤
      fenchelConjugate (fun x : ℝ => ((β * Real.exp (x ^ 2 / (2 * n)) : ℝ) : EReal)) u :=
    le_iSup (fun x : ℝ => (inner ℝ u x : EReal) -
      ((β * Real.exp (x ^ 2 / (2 * n)) : ℝ) : EReal)) z
  rw [he, ← EReal.coe_sub, EReal.coe_le_coe_iff] at hd
  have hu := hd.trans (h1.trans (h2.trans h3))
  have hs : Real.sqrt n * |u| / β = Real.exp 1 * |u| * n / ε := by
    unfold β
    rw [div_div_eq_mul_div]
    have eq := Real.sq_sqrt hn.le
    ring_nf
    rw [eq]
    ring
  rw [hs] at hu
  rw [show inner ℝ u z = z * u from rfl] at hu
  change ε - ktWealth ε c T + u * z ≤
    |u| * Real.sqrt (2 * n * Real.log (1 + Real.exp 1 * |u| * n / ε)) + ε - β
  linarith

#print axioms BanditRL.OnlineConvex.lambertW_spec
#print axioms BanditRL.OnlineConvex.lambertW_le_log
#print axioms BanditRL.OnlineConvex.exp_square_conjugate

end
end Tests.OnlineLambert
