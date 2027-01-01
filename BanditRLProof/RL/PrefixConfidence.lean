import BanditRLProof.RL.LinUCBRadius
import BanditRLProof.OFULFiniteActionOptimism

/-!
Agarwal et al., June 27, 2026. Corollary A.17, p. 196. Control the determinant at every prefix through K,
then combine the score, ridge bias and prediction width on a fixed path.
-/

open Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.StageConfidence

/-- The confidence radius in Corollary A.17 for positive center count m and failure budget p. -/
def radius (d K : ℕ) (l H p m : ℝ) : ℝ :=
  H * Real.sqrt (d * Real.log (1 + (K : ℝ) / l) + 2 * Real.log (m / p)) +
    2 + Real.sqrt l * H * Real.sqrt d

theorem prefix_log {Ω : Type*} {d : ℕ} (K n : ℕ) (l p m : ℝ)
    (x : ℕ → Ω → Fin d → ℝ) (w : Ω) (hd : 0 < d) (hl : 0 < l) (hp : 0 < p)
    (hm : 0 < m) (hn : n ≤ K) (hx : ∀ i < n, euclideanLength (x i w) ≤ 1) :
    let V := Matrix.scalar (Fin d) l
    let M := V + finiteHorizonFeatureGram x n w
    2 * Real.log (Real.sqrt M.det / Real.sqrt V.det * m / p) ≤
      d * Real.log (1 + (K : ℝ)/l) + 2 * Real.log (m/p) := by
  intro V M
  have hv : V.PosDef := scalarIdentity_posDef l hl
  have ha : M.PosDef := hv.add_posSemidef (finiteHorizonFeatureGram_posSemidef x n w)
  have hb : ∀ i < n, x i w ⬝ᵥ x i w ≤ (1:ℝ)^2 :=
    fun i hi => (Real.sqrt_le_iff.mp (hx i hi)).2
  have hdet : Real.log (M.det / V.det) ≤ LinUCB.logCost d n l 1 := by
    have h := (LinUCB.potential l 1 (fun i => x i w) n hd hl hb).2.1
    rw [regularizedPrefixFeatureGram_zero] at h
    exact h
  have hr := div_pos ha.det_pos hv.det_pos
  rw [← Real.sqrt_div ha.det_pos.le, mul_div_assoc,
    Real.log_mul (Real.sqrt_pos.mpr hr).ne' (div_pos hm hp).ne',
    Real.log_sqrt hr.le,mul_add,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  apply add_le_add_left
  apply hdet.trans
  unfold LinUCB.logCost
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply Real.log_le_log (by positivity)
  apply add_le_add_right
  rw [one_pow,mul_one]
  have hd' : (1:ℝ) ≤ d := by exact_mod_cast hd
  exact div_le_div₀ (Nat.cast_nonneg K) (by exact_mod_cast hn) hl (le_mul_of_one_le_left hl.le hd')

theorem prefix_confidence :
  ∀ {Ω : Type*} {d : ℕ} (K : ℕ) (l H p m : ℝ) (u : Fin d → ℝ)
    (x : ℕ → Ω → Fin d → ℝ) (z e : ℕ → Ω → ℝ) (n : ℕ) (w : Ω),
    0 < d → 2 ≤ K → 1 ≤ l → 0 < H → 0 < p → p < 1 → 1 ≤ m → n ≤ K →
    euclideanLength u ≤ H * Real.sqrt d →
    (∀ i < n, euclideanLength (x i w) ≤ 1) →
    (∀ i < n, z i w = u ⬝ᵥ x i w + e i w) →
    let V := Matrix.scalar (Fin d) l
    let M := V + finiteHorizonFeatureGram x n w
    let Y := finiteHorizonNoiseScore x e n w
    matrixNorm M⁻¹ Y ≤ H * Real.sqrt (2 * Real.log
      (Real.sqrt M.det / Real.sqrt V.det * m / p)) +
      2 * (1 / Real.sqrt K) * Real.sqrt n →
    ∀ a : Fin d → ℝ,
      |finiteHorizonRidgeEstimate V x z n w ⬝ᵥ a - u ⬝ᵥ a| ≤
        radius d K l H p m * confidenceWidth M a := by
  intro Ω d K l H p m u x z e n w hd hK hl hH hp _ hm hn hu hx hz V M Y hy a
  have hl' := zero_lt_one.trans_le hl
  have hv : V.PosDef := scalarIdentity_posDef l hl'
  have ha : M.PosDef := hv.add_posSemidef (finiteHorizonFeatureGram_posSemidef x n w)
  have ht := prefix_log K n l p m x w hd hl' hp (zero_lt_one.trans_le hm) hn hx
  have hk : 0 < (K:ℝ) := by exact_mod_cast (show 0 < K by omega)
  have happrox : 2 * (1 / Real.sqrt K) * Real.sqrt n ≤ 2 := by
    rw [mul_assoc, one_div, ← div_eq_inv_mul]
    exact mul_le_of_le_one_right (by norm_num) ((div_le_one (by positivity)).mpr
      (Real.sqrt_le_sqrt (by exact_mod_cast hn)))
  have hs : matrixNorm M (M⁻¹ *ᵥ Y) = matrixNorm M⁻¹ Y := by
    rw [← Real.sqrt_sq (show 0 ≤ matrixNorm M (M⁻¹ *ᵥ Y) from Real.sqrt_nonneg _),
      matrixNorm_nonsingInv_mulVec_sq M ha]
    rfl
  have hscore : matrixNorm M (M⁻¹ *ᵥ Y) ≤
      H * Real.sqrt (d * Real.log (1 + (K:ℝ)/l) + 2 * Real.log (m/p)) + 2 := by
    rw [hs]
    exact hy.trans (add_le_add (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ht) hH.le) happrox)
  have herr : matrixNorm M (finiteHorizonRidgeEstimate V x z n w - u) ≤
      radius d K l H p m := by
    apply (finiteHorizonRidgeEstimate_error_matrixNorm_le_score_add_bias V hv u x z e n w hz).trans
    unfold radius
    rw [mul_assoc (Real.sqrt l)]
    exact add_le_add hscore (finiteHorizon_scalarRegularizationBias_le l hl' u _ hu x n w)
  rw [← sub_dotProduct]
  exact (abs_dotProduct_le_matrixNorm_mul_confidenceWidth M ha _ a).trans
    (mul_le_mul_of_nonneg_right herr (Real.sqrt_nonneg _))

end BanditRLProof.RL.StageConfidence
