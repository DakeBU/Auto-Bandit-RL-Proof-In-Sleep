import BanditRLProof.RL.InverseGeometry

/-!
Agarwal et al., June 27, 2026. Proof of Lemma A.15 and its offset remark, p. 194. Compare two OFUL scores
at a common feature. The fixed offset cancels before the maximum is taken.
-/

open Set Matrix BanditRLProof.OFUL
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace BanditRLProof.RL.Covering

theorem frobenius_quadratic {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (hx : ‖x‖ ≤ 1) :
    |dotProduct x (A.mulVec x)| ≤ ‖A‖ := by
  have h := Matrix.frobenius_norm_mul A (Matrix.replicateCol Unit x.ofLp)
  rw [← Matrix.replicateCol_mulVec,Matrix.frobenius_norm_replicateCol,
    Matrix.frobenius_norm_replicateCol] at h
  have ha : ‖WithLp.toLp 2 (A.mulVec x)‖ ≤ ‖A‖ :=
    h.trans (mul_le_of_le_one_right (norm_nonneg A) hx)
  exact (dot_bound x (WithLp.toLp 2 (A.mulVec x))).trans
    ((mul_le_mul hx ha (norm_nonneg _) zero_le_one).trans_eq (one_mul _))

theorem root_gap {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ Real.sqrt |x - y| := by
  apply Real.le_sqrt_of_sq_le
  rw [sq_abs]
  have ex := Real.sq_sqrt hx
  have ey := Real.sq_sqrt hy
  rcases le_total x y with h|h
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    nlinarith only [ex,ey,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg x)]
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    nlinarith only [ex,ey,mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt h) (Real.sqrt_nonneg y)]

theorem score_perturbation :
  ∀ {d : ℕ} (x w w' : EuclideanSpace ℝ (Fin d)) (u b b' B l : ℝ)
    (V W : Matrix (Fin d) (Fin d) ℝ),
    ‖x‖ ≤ 1 → 0 < l → b ∈ Icc 0 B → b' ∈ Icc 0 B →
    (V - Matrix.scalar (Fin d) l).PosSemidef →
    (W - Matrix.scalar (Fin d) l).PosSemidef →
    |dotProduct x ((V⁻¹ - W⁻¹).mulVec x)| ≤ ‖V⁻¹ - W⁻¹‖ ∧
    |(u + optimisticScore w V b x) - (u + optimisticScore w' W b' x)| ≤
      ‖w - w'‖ + |b - b'| / Real.sqrt l + B * Real.sqrt ‖V⁻¹ - W⁻¹‖ := by
  intro d x w w' u b b' B l V W hx hl _ hb' hv hw
  have hd := frobenius_quadratic (V⁻¹ - W⁻¹) x hx
  refine ⟨hd,?_⟩
  obtain ⟨h0,h1⟩ := (inverse_geometry hl V hv).2.2 x hx
  have h0' := ((inverse_geometry hl W hw).2.2 x hx).1
  have hg := root_gap h0 h0'
  rw [Matrix.sub_mulVec,dotProduct_sub] at hd
  have hf : |confidenceWidth V x - confidenceWidth W x| ≤ Real.sqrt ‖V⁻¹ - W⁻¹‖ :=
    hg.trans (Real.sqrt_le_sqrt hd)
  have hq : confidenceWidth V x ≤ 1 / Real.sqrt l := by
    have r := Real.sqrt_le_sqrt h1
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one] at r
    exact r
  have ha : |linearValue w x - linearValue w' x| ≤ ‖w - w'‖ := by
    unfold linearValue
    rw [← sub_dotProduct]
    exact (dot_bound (w-w') x).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
  have hb : |(b - b') * confidenceWidth V x| ≤ |b - b'| / Real.sqrt l := by
    rw [abs_mul,abs_of_nonneg (show 0 ≤ confidenceWidth V x from Real.sqrt_nonneg _),
      div_eq_mul_inv]
    simpa only [one_div] using mul_le_mul_of_nonneg_left hq (abs_nonneg (b-b'))
  have hc : |b' * (confidenceWidth V x - confidenceWidth W x)| ≤ B * Real.sqrt ‖V⁻¹ - W⁻¹‖ := by
    rw [abs_mul,abs_of_nonneg hb'.1]
    exact mul_le_mul hb'.2 hf (abs_nonneg _) (hb'.1.trans hb'.2)
  unfold optimisticScore
  rw [show u + (linearValue w x + b * confidenceWidth V x) -
      (u + (linearValue w' x + b' * confidenceWidth W x)) =
      linearValue w x - linearValue w' x + (b-b') * confidenceWidth V x +
        b' * (confidenceWidth V x - confidenceWidth W x) by ring]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add ha hb)) hc)

end BanditRLProof.RL.Covering
