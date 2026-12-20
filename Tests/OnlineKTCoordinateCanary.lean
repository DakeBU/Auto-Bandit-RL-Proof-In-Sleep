import BanditRLProof.OnlineKTCoordinate

open BanditRL.OnlineKT BanditRL.OnlineConvex BanditRL.OnlineLearning
namespace Tests.OnlineKTCoordinate
noncomputable section

private abbrev V := EuclideanSpace ℝ (Fin 2)
private def vec (a b : ℝ) : V := WithLp.toLp 2 ![a, b]
private def g (_ : ℕ) := vec 2 (-2)
private def coupled (_ : ℕ) (x : V) := |2 * x 0 - 2 * x 1 + 8|

private theorem bound (t : ℕ) : ‖(g t).ofLp‖ ≤ 2 := by
  rw [pi_norm_le_iff_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
  intro i
  fin_cases i <;> norm_num [g, vec]

-- A Euclidean norm bound with this same constant would reject this stream.
example : 2 < ‖g 0‖ := by
  have h : ‖g 0‖ ^ 2 = 8 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    norm_num [Fin.sum_univ_two, g, vec]
  nlinarith [norm_nonneg (g 0)]

private theorem played (t : ℕ) (ht : t < 2) :
    ktVectorPredict 2 2 g t 0 = -(t : ℝ) ∧ ktVectorPredict 2 2 g t 1 = (t : ℝ) := by
  interval_cases t <;> norm_num [ktVectorPredict, ktPredict, ktPrefix, ktWealth, g, vec,
    Finset.sum_range_succ]

private theorem support (t : ℕ) (ht : t < 2) :
    g t ∈ SourceSubdifferential (fun x => (coupled t x : EReal)) (ktVectorPredict 2 2 g t) := by
  intro y
  rw [← EReal.coe_add, EReal.coe_le_coe_iff, PiLp.inner_apply, Fin.sum_univ_two]
  let p := ktVectorPredict 2 2 g t
  change |2 * p 0 - 2 * p 1 + 8| +
    ((y 0 - p 0) * 2 + (y 1 - p 1) * (-2)) ≤ |2 * y 0 - 2 * y 1 + 8|
  have ht' : (t : ℝ) < 2 := by exact_mod_cast ht
  have hpos : 0 ≤ 2 * p 0 - 2 * p 1 + 8 := by
    unfold p
    rw [(played t ht).1, (played t ht).2]
    linarith
  rw [abs_of_nonneg hpos]
  linarith [le_abs_self (2 * y 0 - 2 * y 1 + 8)]

-- The loss is coupled. The comparator makes it zero in both rounds.
example : comparatorRegret coupled (ktVectorPredict 2 2 g) (vec (-2) 2) 2 = 12 := by
  norm_num [comparatorRegret, coupled, vec, Finset.sum_range_succ,
    (played 0 (by decide)).1, (played 0 (by decide)).2,
    (played 1 (by decide)).1, (played 1 (by decide)).2]

-- At comparator zero the two estimates each equal d ε L.
example : comparatorRegret coupled (ktVectorPredict 2 2 g) 0 2 ≤ 8 := by
  have h := ktVectorPredict_regret 2 2 (by norm_num) (by norm_num)
    coupled g 2 support (fun t _ => bound t) 0
  have hu := h.1.trans h.2
  norm_num at hu
  exact hu

example (u : V) : comparatorRegret coupled (ktVectorPredict 2 2 g) u 0 ≤ 8 := by
  have h := ktVectorPredict_regret 2 2 (by norm_num) (by norm_num)
    coupled g 0 (by simp) (by simp) u
  have hu := h.1.trans h.2
  norm_num at hu
  exact hu

example (loss : ℕ → EuclideanSpace ℝ (Fin 0) → ℝ) (T : ℕ) :
    comparatorRegret loss (ktVectorPredict 2 2 (fun _ => 0)) 0 T ≤ 0 := by
  have hg (t : ℕ) (_ : t < T) : (0 : EuclideanSpace ℝ (Fin 0)) ∈
      SourceSubdifferential (fun x => (loss t x : EReal)) (ktVectorPredict 2 2 (fun _ => 0) t) := by
    intro y
    rw [Subsingleton.elim (ktVectorPredict 2 2 (fun _ => 0) t) y]
    simp
  have h := ktVectorPredict_regret 2 2 (by norm_num) (by norm_num) loss (fun _ => 0) T
    hg (by
      intro t _
      change ‖(0 : Fin 0 → ℝ)‖ ≤ 2
      norm_num) 0
  simpa using h.1

#print axioms BanditRL.OnlineKT.ktVectorPredict_past
#print axioms BanditRL.OnlineKT.ktVectorPredict_update
#print axioms BanditRL.OnlineKT.ktVectorPredict_regret

end
end Tests.OnlineKTCoordinate
