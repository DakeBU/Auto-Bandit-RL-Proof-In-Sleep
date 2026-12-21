import BanditRLProof.OnlineFenchelShape
import Mathlib.Analysis.MeanInequalities

/-!
Orabona, arXiv 1912.13213v10, Example 6.20, pp. 71–72. Weighted arithmetic and geometric means give the upper bound.
The resulting formula gives Young’s inequality without invoking it in the proof.
-/

noncomputable section

namespace BanditRL.OnlineConvex

/-- Example 6.20 on the closed nonnegative half-line. Negative inputs have value positive infinity. -/
def positivePower (p x : ℝ) : EReal := if 0 ≤ x then ((x ^ p / p : ℝ) : EReal) else ⊤

theorem half_line_power_conjugate :
  ∀ p : ℝ, 1 < p → ∀ u : ℝ,
    let q := p / (p - 1)
    let x := u ^ (1 / (p - 1))
    fenchelConjugate (positivePower p) u =
      (if u < 0 then 0 else ((u ^ q / q : ℝ) : EReal)) ∧
    (0 ≤ u → 0 ≤ x ∧ (inner ℝ u x : EReal) - positivePower p x =
      fenchelConjugate (positivePower p) u) := by
  intro p hp u q x
  have hp0 := zero_lt_one.trans hp
  have pair (t : ℝ) : inner ℝ u t = t*u := by
    rw [mul_comm]
    exact RCLike.inner_apply' u t
  have witness (t : ℝ) : (inner ℝ u t : EReal) - positivePower p t ≤
      fenchelConjugate (positivePower p) u :=
    le_iSup (fun z => (inner ℝ u z : EReal) - positivePower p z) t
  rcases lt_or_ge u 0 with hu|hu
  · rw [if_pos hu]
    refine ⟨le_antisymm ?_ ?_,fun h => (hu.not_ge h).elim⟩
    · rw [← EReal.coe_zero]
      apply (fenchel_cap _ _ _).mpr
      intro t
      unfold positivePower
      split_ifs with ht
      · rw [EReal.coe_le_coe_iff,pair,sub_zero]
        exact (mul_nonpos_of_nonneg_of_nonpos ht hu.le).trans
          (div_nonneg (Real.rpow_nonneg ht _) hp0.le)
      · exact le_top
    · simpa [positivePower, Real.zero_rpow hp0.ne'] using witness 0
  have hpq : p.HolderConjugate q := (Real.holderConjugate_iff_eq_conjExponent hp).mpr rfl
  have hx : 0 ≤ x := Real.rpow_nonneg hu _
  have hm : 0 < p - 1 := sub_pos.mpr hp
  have hq : 1 / (p - 1) * p = q := by unfold q; ring
  have hq' : 1 / (p - 1) + 1 = q := by
    unfold q
    field_simp
    ring
  have attained : (inner ℝ u x : EReal) - positivePower p x = ((u ^ q / q : ℝ) : EReal) := by
    have hxpow : x ^ p = u ^ q := by unfold x; rw [← Real.rpow_mul hu,hq]
    have hxu : x * u = u ^ q := by
      rw [← hq', Real.rpow_add_of_nonneg hu (by positivity) zero_le_one,Real.rpow_one]
    rw [positivePower,if_pos hx,← EReal.coe_sub,pair,hxpow,hxu,div_eq_mul_inv,div_eq_mul_inv,
      ← hpq.one_sub_inv,mul_sub,mul_one]
  have upper : fenchelConjugate (positivePower p) u ≤ ((u ^ q / q : ℝ) : EReal) := by
    apply (fenchel_cap _ _ _).mpr
    intro t
    unfold positivePower
    split_ifs with ht
    · rw [EReal.coe_le_coe_iff,pair,sub_le_iff_le_add]
      have bound := Real.geom_mean_le_arith_mean2_weighted hpq.inv_nonneg hpq.symm.inv_nonneg
        (Real.rpow_nonneg ht p) (Real.rpow_nonneg hu q) hpq.inv_add_inv_eq_one
      simpa [← Real.rpow_mul,ht,hu,hpq.ne_zero,hpq.symm.ne_zero,div_eq_inv_mul] using bound
    · exact le_top
  rw [if_neg hu.not_gt]
  have eq := le_antisymm upper (attained ▸ witness x :
    ((u ^ q / q : ℝ) : EReal) ≤ fenchelConjugate (positivePower p) u)
  exact ⟨eq,fun _ => ⟨hx,attained.trans eq.symm⟩⟩

theorem young_from_half_line :
  ∀ p q : ℝ, 1 < p → 1 < q → 1/p + 1/q = 1 →
    ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → x*y ≤ x ^ p / p + y ^ q / q := by
  intro p q hp _ he x y hx hy
  have hpq := Real.holderConjugate_iff.mpr ⟨hp, by simpa only [one_div] using he⟩
  have bound := (half_line_power_conjugate p hp y).1
  rw [if_neg hy.not_gt,← hpq.conjugate_eq] at bound
  have h := (fenchel_cap _ _ _).mp bound.le x
  have pair : inner ℝ y x = y*x := RCLike.inner_apply' y x
  rw [positivePower,if_pos hx,EReal.coe_le_coe_iff,pair] at h
  simpa only [mul_comm y x] using sub_le_iff_le_add.mp h

end BanditRL.OnlineConvex
