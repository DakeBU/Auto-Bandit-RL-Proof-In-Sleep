import BanditRLProof.OFULFiniteActionOptimism
import Mathlib.Analysis.Matrix.Normed

/-!
Agarwal et al., June 27, 2026. Proof of Lemma A.15, p. 194. A positive lower bound on the matrix gives
both a bound along one feature and a Frobenius bound for the whole inverse.
-/

open Set Matrix BanditRLProof.OFUL
open scoped Matrix.Norms.Frobenius

noncomputable section

namespace BanditRLProof.RL.Covering

theorem dot_bound {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    |dotProduct x y| ≤ ‖x‖ * ‖y‖ := by
  simpa only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial,mul_comm] using
    abs_real_inner_le_norm y x

theorem inverse_action {d : ℕ} {l : ℝ} (hl : 0 < l)
    (V : Matrix (Fin d) (Fin d) ℝ) (hp : (V - Matrix.scalar (Fin d) l).PosSemidef)
    (x : EuclideanSpace ℝ (Fin d)) :
    ‖WithLp.toLp 2 (V⁻¹.mulVec x)‖ ≤ ‖x‖ / l := by
  have hv : V.PosDef := by
    simpa only [add_sub_cancel] using (scalarIdentity_posDef l hl).add_posSemidef hp
  let z : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (V⁻¹.mulVec x)
  have hz : V.mulVec z = x.ofLp := posDef_mulVec_nonsingInv_mulVec V hv _
  have hs : (Matrix.scalar (Fin d) l).mulVec z = l • z.ofLp := by
    ext i
    simp [Matrix.mulVec, Matrix.scalar_apply, Matrix.diagonal_apply, dotProduct]
  have h := hp.dotProduct_mulVec_nonneg z.ofLp
  rw [star_trivial,Matrix.sub_mulVec,hz,hs,dotProduct_sub,dotProduct_smul,smul_eq_mul] at h
  have hzz : dotProduct z z = ‖z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [dotProduct,Real.norm_eq_abs,sq_abs]
    simp only [pow_two]
  rw [hzz] at h
  change ‖z‖ ≤ ‖x‖ / l
  by_cases h0 : ‖z‖ = 0
  · rw [h0]
    positivity
  have h1 := lt_of_le_of_ne (norm_nonneg z) (Ne.symm h0)
  have h2 := (le_abs_self _).trans (dot_bound z x)
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_left _ h1
  nlinarith only [h,h2]

theorem frobenius_columns {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) :
    ‖A‖ ^ 2 = ∑ j, ‖WithLp.toLp 2 (A.col j)‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def,← Real.sqrt_eq_rpow,Real.sq_sqrt (by positivity)]
  rw [Finset.sum_comm]
  simp only [Real.rpow_two,EuclideanSpace.norm_sq_eq,Matrix.col_apply]

theorem inverse_geometry :
  ∀ {d : ℕ} {l : ℝ}, 0 < l → ∀ V : Matrix (Fin d) (Fin d) ℝ,
    (V - Matrix.scalar (Fin d) l).PosSemidef →
    V⁻¹ ∈ selfAdjoint.submodule ℝ (Matrix (Fin d) (Fin d) ℝ) ∧
    ‖V⁻¹‖ ≤ Real.sqrt d / l ∧
    ∀ x : EuclideanSpace ℝ (Fin d), ‖x‖ ≤ 1 →
      0 ≤ dotProduct x (V⁻¹.mulVec x) ∧ dotProduct x (V⁻¹.mulVec x) ≤ 1 / l := by
  intro d l hl V hp
  have hv : V.PosDef := by
    simpa only [add_sub_cancel] using (scalarIdentity_posDef l hl).add_posSemidef hp
  refine ⟨hv.inv.isHermitian, ?_, ?_⟩
  · have hcol (i : Fin d) : ‖WithLp.toLp 2 (V⁻¹.col i)‖ ≤ 1 / l := by
      have h := inverse_action hl V hp (WithLp.toLp 2 (Pi.single i 1))
      rw [WithLp.ofLp_toLp,Matrix.mulVec_single_one] at h
      simpa [EuclideanSpace.norm_eq,Pi.single_apply] using h
    apply le_of_sq_le_sq _ (by positivity)
    rw [frobenius_columns,div_pow,Real.sq_sqrt (by positivity)]
    calc
      _ ≤ ∑ _ : Fin d, (1 / l)^2 := Finset.sum_le_sum fun i _ =>
        pow_le_pow_left₀ (norm_nonneg _) (hcol i) _
      _ = _ := by simp [div_eq_mul_inv]
  · intro x hx
    refine ⟨hv.inv.posSemidef.dotProduct_mulVec_nonneg _,?_⟩
    have hi := (inverse_action hl V hp x).trans (div_le_div_of_nonneg_right hx hl.le)
    exact (le_abs_self _).trans ((dot_bound x (WithLp.toLp 2 (V⁻¹.mulVec x))).trans
      ((mul_le_mul hx hi (norm_nonneg _) zero_le_one).trans_eq (one_mul _)))

end BanditRLProof.RL.Covering
