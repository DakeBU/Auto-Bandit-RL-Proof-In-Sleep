import BanditRLProof.RL.LinUCBRegret
import BanditRLProof.OFULScalarRegularizationBias

/-!
Agarwal et al., June 27, 2026, Chapter 5, pp. 68 and 71–72. From the noise score to ridge confidence at a fixed prefix.
The last comparison on p. 72 is sufficient for membership. It can be strict.
-/

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- Squared confidence radius from Theorem 5.4, used in Proposition 5.7. No unit floor is applied. -/
def radiusSq (d : ℕ) (s W B p : ℝ) (n : ℕ) : ℝ :=
  s^2 * (2 + 4 * d * Real.log (1 + (n:ℝ) * B^2 * W^2 / (d * s^2)) + 8 * Real.log (4/p))

theorem radius_comparison (d n : ℕ) (s W B p b : ℝ)
    (hd : 0 < d) (hs : 0 < s) (hW : 0 < W) (hp : 0 < p) (hp' : p < 1)
    (hb : 0 ≤ b) (hb' : b ≤ logCost d n (s^2 / W^2) B - 2 * Real.log p) :
    (s + s * Real.sqrt b)^2 ≤ radiusSq d s W B p n := by
  have ht : (n:ℝ)*B^2 / ((d:ℝ)*(s^2/W^2)) = (n:ℝ)*B^2*W^2 / (d*s^2) := by
    field_simp
  have hL : 0 ≤ logCost d n (s^2 / W^2) B :=
    mul_nonneg (Nat.cast_nonneg d) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have h4 := Real.log_nonneg (show (1:ℝ) ≤ 4 by norm_num)
  have h1 := Real.log_nonpos hp.le hp'.le
  have htwo : (1 + Real.sqrt b)^2 ≤ 2 + 2*b := by
    nlinarith [sq_nonneg (1 - Real.sqrt b),Real.sq_sqrt hb]
  unfold logCost at hb' hL
  rw [ht] at hb' hL
  rw [← mul_one_add, mul_pow, radiusSq, Real.log_div (by norm_num : (4:ℝ) ≠ 0) hp.ne']
  exact mul_le_mul_of_nonneg_left (by linarith) (sq_nonneg _)

theorem local_coverage :
  ∀ {d : ℕ} (s W B p : ℝ) (u : Fin d → ℝ)
    (x : ℕ → Fin d → ℝ) (r e : ℕ → ℝ) (n : ℕ),
    0 < d → 0 < s → 0 < W → 0 < p → p < 1 → euclideanLength u ≤ W →
    (∀ i < n, x i ⬝ᵥ x i ≤ B^2) →
    (∀ i < n, r i = u ⬝ᵥ x i + e i) →
    let l := s^2 / W^2
    let V := Matrix.scalar (Fin d) l
    let A := regularizedPrefixFeatureGram l x n
    let z : Fin d → ℝ := fun j => ∑ i ∈ Finset.range n, x i j * e i
    let b := 2 * Real.log (Real.sqrt A.det / Real.sqrt V.det / p)
    z ⬝ᵥ (A⁻¹ *ᵥ z) ≤ s^2 * b →
      matrixNorm A (finiteHorizonRidgeEstimate V
        (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) n () - u) ≤
          Real.sqrt l * euclideanLength u + s * Real.sqrt b ∧
      covered l (radiusSq d s W B p) x r u n := by
  intro d s W B p u x r e n hd hs hW hp hp' hu hx hr l V A z b hz
  have hl : 0 < l := div_pos (sq_pos_of_pos hs) (sq_pos_of_pos hW)
  have hV : V.PosDef := scalarIdentity_posDef l hl
  have hA : A.PosDef := regularizedPrefixFeatureGram_posDef l hl x n
  have hb : 0 ≤ b := by
    apply le_of_mul_le_mul_left _ (sq_pos_of_pos hs)
    rw [mul_zero]
    exact (hA.inv.posSemidef.dotProduct_mulVec_nonneg z).trans hz
  let X := fun i (_ : Unit) => x i
  let R := fun i (_ : Unit) => r i
  let D := fun i (_ : Unit) => e i
  let v := finiteHorizonRidgeEstimate V X R n () - u
  have hscore : matrixNorm A (A⁻¹ *ᵥ z) ≤ s * Real.sqrt b := by
    rw [← Real.sqrt_sq (show 0 ≤ matrixNorm A (A⁻¹ *ᵥ z) from Real.sqrt_nonneg _),
      matrixNorm_nonsingInv_mulVec_sq A hA]
    simpa only [Real.sqrt_mul (sq_nonneg s),Real.sqrt_sq hs.le] using Real.sqrt_le_sqrt hz
  have herr : matrixNorm A v ≤ Real.sqrt l * euclideanLength u + s * Real.sqrt b := by
    rw [add_comm]
    apply (finiteHorizonRidgeEstimate_error_matrixNorm_le_score_add_bias
      V hV u X R D n () hr).trans
    exact add_le_add hscore (finiteHorizon_scalarRegularizationBias_le
      l hl u (euclideanLength u) le_rfl X n ())
  refine ⟨herr,?_⟩
  have hdet : Real.log (A.det / V.det) ≤ logCost d n l B := by
    have h := (potential l B x n hd hl hx).2.1
    rw [regularizedPrefixFeatureGram_zero] at h
    exact h
  have hb' : b ≤ logCost d n l B - 2 * Real.log p := by
    unfold b
    have hdv := div_pos hA.det_pos hV.det_pos
    rw [← Real.sqrt_div hA.det_pos.le,Real.log_div (Real.sqrt_pos.mpr hdv).ne' hp.ne',
      Real.log_sqrt hdv.le]
    linarith
  have hcap : Real.sqrt l * W = s := by
    unfold l
    rw [Real.sqrt_div (sq_nonneg s), Real.sqrt_sq hs.le, Real.sqrt_sq hW.le,
      div_mul_cancel₀ _ hW.ne']
  have hf : matrixNorm A v ≤ s + s * Real.sqrt b :=
    herr.trans (add_le_add_left ((mul_le_mul_of_nonneg_left hu (Real.sqrt_nonneg l)).trans_eq hcap) _)
  change v ⬝ᵥ (A *ᵥ v) ≤ radiusSq d s W B p n
  rw [← matrixNorm_sq A hA]
  exact (pow_le_pow_left₀ (Real.sqrt_nonneg _) hf 2).trans
    (radius_comparison d n s W B p b hd hs hW hp hp' hb hb')

end BanditRLProof.RL.LinUCB
