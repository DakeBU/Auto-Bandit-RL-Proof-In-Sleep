import BanditRLProof.OnlineCoordinateEndpoint

/-!
Francesco Orabona, arXiv 1912.13213v10, Section 4.2.2, p. 41.
Use finite Hölder conjugates and a signed power of a unit functional, then scale back to an arbitrary functional with zero treated separately.
-/

open Set BanditRL.OnlineLearning.GroupNorm
open scoped InnerProductSpace ENNReal
noncomputable section
namespace BanditRL.OnlineConvex

theorem finite_conjugate_bound {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (u x : EuclideanSpace ℝ ι) :
    inner ℝ u x ≤ coordLp q u * coordLp p x := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  have hq1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq]
    exact (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp (lt_top_iff_ne_top.mpr hp)
  have he : Real.HolderConjugate q.toReal p.toReal := ENNReal.HolderConjugate.toReal hq1
  rw [coordinate_norm_formula p (ENNReal.HolderConjugate.one_le p q) hp,
    coordinate_norm_formula q (ENNReal.HolderConjugate.one_le q p) hq]
  erw [EuclideanSpace.inner_eq_star_dotProduct u x, star_trivial, dotProduct, mul_comm]
  exact Real.inner_le_Lp_mul_Lq Finset.univ x.ofLp u.ofLp he.symm

theorem finite_conjugate_unit {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (u : EuclideanSpace ℝ ι) (hu : coordLp q u = 1) :
    ∃ x : EuclideanSpace ℝ ι, coordLp p x = 1 ∧ inner ℝ u x = 1 := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  have hq1 : 1 < q.toReal := by
    rw [← ENNReal.toReal_one, ENNReal.toReal_lt_toReal ENNReal.one_ne_top hq]
    exact (ENNReal.HolderConjugate.lt_top_iff_one_lt p q).mp (lt_top_iff_ne_top.mpr hp)
  have he : Real.HolderConjugate q.toReal p.toReal := ENNReal.HolderConjugate.toReal hq1
  have hq0 : 0 < q.toReal := zero_lt_one.trans hq1
  have total : ∑ i, |u i| ^ q.toReal = 1 := by
    rw [coordinate_norm_formula q (ENNReal.HolderConjugate.one_le q p) hq, one_div] at hu
    have h := congrArg (fun t : ℝ => t ^ q.toReal) hu
    dsimp only at h
    rwa [Real.rpow_inv_rpow (Finset.sum_nonneg fun _ _ => Real.rpow_nonneg (abs_nonneg _) _)
      hq0.ne', Real.one_rpow] at h
  let b := fun i => |u i| ^ (q.toReal - 1)
  let x : EuclideanSpace ℝ ι := WithLp.toLp 2 (fun i => if 0 ≤ u i then b i else -(b i))
  have hb (i : ι) : |x i| = b i := by
    have h : 0 ≤ b i := Real.rpow_nonneg (abs_nonneg _) _
    simp [x, apply_ite abs, abs_of_nonneg h]
  refine ⟨x, ?_, ?_⟩
  · rw [coordinate_norm_formula p (ENNReal.HolderConjugate.one_le p q) hp]
    have idem (i : ι) : |x i| ^ p.toReal = |u i| ^ q.toReal := by
      rw [hb]
      unfold b
      rw [← Real.rpow_mul (abs_nonneg _) _ _, he.sub_one_mul_conj]
    simp_rw [idem]
    rw [total, Real.one_rpow]
  · erw [EuclideanSpace.inner_eq_star_dotProduct u x, star_trivial, dotProduct]
    refine Eq.trans ?_ total
    refine Finset.sum_congr rfl fun i _ => ?_
    have pair : x i * u i = b i * |u i| := by
      by_cases h : 0 ≤ u i
      · simp [x,h,abs_of_nonneg h]
      · simp [x,h,abs_of_neg (lt_of_not_ge h)]
    rw [pair]
    by_cases hu0 : u i = 0
    · simp [hu0, Real.zero_rpow hq0.ne']
    · exact (Real.rpow_add_one (abs_ne_zero.mpr hu0) (q.toReal-1)).symm.trans
        (by rw [sub_add_cancel])

theorem finite_conjugate_witness {ι : Type*} [Fintype ι] (p q : ℝ≥0∞) (hc : p⁻¹ + q⁻¹ = 1)
    (hp : p ≠ ∞) (hq : q ≠ ∞) (u : EuclideanSpace ℝ ι) :
    ∃ x : EuclideanSpace ℝ ι, coordLp p x ≤ 1 ∧ inner ℝ u x = coordLp q u := by
  letI : ENNReal.HolderConjugate p q := ENNReal.holderConjugate_iff.mpr hc
  have h := coordinate_norm_law (ι := ι) q (ENNReal.HolderConjugate.one_le q p)
  by_cases hu : u = 0
  · refine ⟨0, ?_, ?_⟩
    · rw [((coordinate_norm_law p (ENNReal.HolderConjugate.one_le p q)).2.1 _).mpr rfl]
      exact zero_le_one
    · rw [inner_zero_right,(h.2.1 u).mpr hu]
  have hn : 0 < coordLp q u := (h.1 u).lt_of_ne (Ne.symm (mt (h.2.1 u).mp hu))
  have he : coordLp q ((coordLp q u)⁻¹ • u) = 1 := by
    rw [h.2.2.1, abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']
  obtain ⟨x,hx,hux⟩ := finite_conjugate_unit p q hc hp hq _ he
  rw [real_inner_smul_left] at hux
  refine ⟨x,hx.le,?_⟩
  have e := congrArg (fun a => coordLp q u * a) hux
  dsimp only at e
  rwa [← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul, mul_one] at e

end BanditRL.OnlineConvex
