import BanditRLProof.OnlineSquareScale

/-!
Orabona, arXiv 1912.13213v10, Theorem A.7, p. 293. Strict optimality before and after rescaling.
The signed optimizer attains the extended-real supremum, including at zero.
-/

open scoped NNReal
open SignType

noncomputable section

namespace BanditRL.OnlineConvex

theorem square_stationary (u : ℝ) :
    let w : ℝ := lambertW (u^2).toNNReal
    let q := (sign u : ℝ) * Real.sqrt w
    q^2 = w ∧ Real.exp (q^2/2) * q = u := by
  intro w q
  have hw : 0 ≤ w := (lambertW (u^2).toNNReal).property
  have he : w * Real.exp w = u^2 := by
    rw [← Real.coe_toNNReal _ (sq_nonneg u)]
    exact (lambertW_spec (u^2).toNNReal).1
  have hs : Real.sqrt w * Real.exp (w/2) = |u| := by
    have h := congrArg Real.sqrt he
    rw [Real.sqrt_mul hw,Real.sqrt_sq_eq_abs,show Real.exp w = Real.exp (w/2)^2 by
      rw [sq,← Real.exp_add,add_halves],Real.sqrt_sq (Real.exp_pos _).le] at h
    exact h
  have heq : q * Real.exp (w/2) = u := by
    unfold q
    rw [mul_assoc,hs,sign_mul_abs]
  have hq : q^2 = w := by
    apply mul_right_cancel₀ (Real.exp_pos w).ne'
    rw [he,show Real.exp w = Real.exp (w/2)^2 by rw [sq,← Real.exp_add,add_halves],
      ← mul_pow,heq]
  exact ⟨hq,by rw [hq,mul_comm,heq]⟩

theorem square_standard :
  ∀ u : ℝ,
    let q := (sign u : ℝ) * Real.sqrt (lambertW (u^2).toNNReal)
    ∀ y : ℝ, y ≠ q → u*y - Real.exp (y^2/2) < u*q - Real.exp (q^2/2) := by
  intro u q y hy
  exact square_strict q y u (square_stationary u).2 hy

theorem square_optimizer :
  ∀ (a b θ : ℝ), 0 < a → 0 < b →
    let w : ℝ := lambertW (a*θ^2/b^2).toNNReal
    let q := (sign θ : ℝ) * Real.sqrt a * Real.sqrt w
    let g := fun x : ℝ => θ*x - b*Real.exp (x^2/(2*a))
    (∀ x, x ≠ q → g x < g q) ∧
    fenchelConjugate (fun x : ℝ => ((b*Real.exp (x^2/(2*a)) : ℝ) : EReal)) θ =
      (g q : EReal) := by
  intro a b θ ha hb w q g
  let u := Real.sqrt a * θ / b
  let r := (sign u : ℝ) * Real.sqrt (lambertW (u^2).toNNReal)
  have hs := Real.sqrt_pos.2 ha
  have hu : u^2 = a*θ^2/b^2 := by
    rw [show u = Real.sqrt a * θ / b from rfl, div_pow,mul_pow,Real.sq_sqrt ha.le]
  have hsg : sign u = sign θ := by
    rcases lt_trichotomy θ 0 with h|h|h
    · exact (sign_neg (div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hs h) hb)).trans
        (sign_neg h).symm
    · simp [u,h]
    · exact (sign_pos (div_pos (mul_pos hs h) hb)).trans (sign_pos h).symm
  have hq : q = Real.sqrt a * r := by
    unfold q r w
    rw [hu,hsg]
    ring
  obtain ⟨hbj,hf⟩ := square_rescale a b θ ha hb
  have hm : ∀ x, x ≠ q → g x < g q := by
    intro x hx
    obtain ⟨y,rfl⟩ := hbj.2 x
    have hne : y ≠ r := by rintro rfl; exact hx hq.symm
    rw [hq]
    unfold g
    rw [hf,hf]
    exact mul_lt_mul_of_pos_left (square_standard u y hne) hb
  refine ⟨hm,le_antisymm ?_ ?_⟩
  · apply iSup_le
    intro x
    rw [← EReal.coe_sub,EReal.coe_le_coe_iff]
    change x * θ - _ ≤ _
    rw [mul_comm x θ]
    exact (eq_or_ne x q).elim (by rintro rfl; exact le_rfl) fun h => (hm x h).le
  · refine le_iSup_of_le q ?_
    rw [← EReal.coe_sub,EReal.coe_le_coe_iff]
    change _ ≤ q * θ - _
    rw [mul_comm q θ]

end BanditRL.OnlineConvex
