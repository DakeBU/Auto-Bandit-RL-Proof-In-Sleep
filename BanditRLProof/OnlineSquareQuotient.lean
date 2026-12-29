import BanditRLProof.OnlineLambertIdentities

/-!
Orabona, arXiv 1912.13213v10, Theorem A.7, p. 293. Its first formula is valid at every input. The second
requires nonzero dual input. At zero the value is minus the scale parameter.
-/

open scoped NNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem square_quotient :
  ∀ (a b θ : ℝ), 0 < a → 0 < b →
    let w : ℝ := lambertW (a*θ^2/b^2).toNNReal
    let c := Real.sqrt a * |θ|
    let v := fenchelConjugate (fun x : ℝ => ((b*Real.exp (x^2/(2*a)) : ℝ) : EReal)) θ
    v = ((c * Real.sqrt w - b * Real.exp (w/2) : ℝ) : EReal) ∧
    (v = ((c * (Real.sqrt w - 1/Real.sqrt w) : ℝ) : EReal) ↔ θ ≠ 0) ∧
    (θ = 0 → w = 0 ∧ v = ((-b : ℝ) : EReal)) := by
  intro a b θ ha hb w c v
  have hval : v = ((c * Real.sqrt w - b * Real.exp (w/2) : ℝ) : EReal) := by
    have h := (exp_square_conjugate a b ha hb θ).1
    rw [Real.sqrt_mul ha.le] at h
    unfold v c w
    rw [h]
    congr 1
    ring
  refine ⟨hval,?_⟩
  rw [hval]
  by_cases hθ : θ = 0
  · subst θ
    have hw : w = 0 := by
      apply mul_right_cancel₀ (Real.exp_pos w).ne'
      have he : w * Real.exp w = ((a*0^2/b^2).toNNReal : ℝ) := (lambertW_spec _).1
      simpa using he
    simp [hw,c,hb.ne']
  · have ht : 0 < a*θ^2/b^2 := by positivity
    have ht' : 0 < (a*θ^2/b^2).toNNReal := Real.toNNReal_pos.mpr ht
    obtain ⟨hw,he,_,_⟩ := lambert_identities _ ht'
    change 0 < w at hw
    change Real.exp (w/2) = Real.sqrt (((a*θ^2/b^2).toNNReal:ℝ)/w) at he
    rw [Real.coe_toNNReal _ ht.le,Real.sqrt_div ht.le,Real.sqrt_div (by positivity),
      Real.sqrt_mul ha.le,Real.sqrt_sq_eq_abs,Real.sqrt_sq hb.le] at he
    have hcost : b * Real.exp (w/2) = c / Real.sqrt w := by
      rw [he]
      unfold c
      field_simp
    refine ⟨iff_of_true ?_ hθ,fun h => (hθ h).elim⟩
    rw [hcost,EReal.coe_eq_coe_iff]
    ring

end BanditRL.OnlineConvex
