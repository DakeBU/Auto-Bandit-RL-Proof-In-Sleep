import BanditRLProof.OFULSelectedWidthSummation

/-!
Agarwal et al., June 27, 2026, Section 5.3.1, pp. 70–71. Determinant growth and the sum of clipped squared widths.
The determinant product also covers zero dimensions. The logarithmic estimate uses positive dimension.
-/

open MeasureTheory Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- Inverse-Gram width of the next action before updating the prefix. -/
def widthAt {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (t : ℕ) : ℝ :=
  confidenceWidth (regularizedPrefixFeatureGram l x t) (x t)

/-- Dimension times the logarithmic trace bound in Lemma 5.12. -/
def logCost (d T : ℕ) (l B : ℝ) : ℝ :=
  d * Real.log (1 + (T:ℝ) * B^2 / ((d:ℝ) * l))

theorem width_square {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (t : ℕ) (hl : 0 < l) :
    (widthAt l x t)^2 =
      x t ⬝ᵥ ((regularizedPrefixFeatureGram l x t)⁻¹ *ᵥ x t) :=
  matrixNorm_sq _ (regularizedPrefixFeatureGram_posDef l hl x t).inv _

theorem growth :
  ∀ {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (T : ℕ), 0 < l →
    (regularizedPrefixFeatureGram l x T).det =
      (regularizedPrefixFeatureGram l x 0).det *
        ∏ t ∈ Finset.range T, (1 + (widthAt l x t)^2) := by
  intro d l x T hl
  induction T with
  | zero => simp
  | succ t ih =>
    rw [det_regularizedPrefixFeatureGram_succ l hl, ih, Finset.prod_range_succ,
      width_square l x t hl, mul_assoc]

theorem normalize_det {d : ℕ} (l : ℝ) (x : ℕ → Fin d → ℝ) (T : ℕ) (hl : 0 < l) :
    (regularizedPrefixFeatureGram l x T).det / (regularizedPrefixFeatureGram l x 0).det =
      (1 + l⁻¹ • prefixFeatureGram x T).det := by
  have h : regularizedPrefixFeatureGram l x T =
      l • (1 + l⁻¹ • prefixFeatureGram x T) := by
    rw [smul_add, smul_smul, mul_inv_cancel₀ hl.ne', one_smul]
    unfold regularizedPrefixFeatureGram
    congr 1
    ext i j
    by_cases e : i = j <;> simp [e, Matrix.scalar_apply]
  rw [h, Matrix.det_smul, det_regularizedPrefixFeatureGram_zero]
  exact mul_div_cancel_left₀ _ (pow_ne_zero _ hl.ne')

theorem potential :
  ∀ {d : ℕ} (l B : ℝ) (x : ℕ → Fin d → ℝ) (T : ℕ), 0 < d → 0 < l →
    (∀ t < T, x t ⬝ᵥ x t ≤ B^2) →
    let g := Real.log ((regularizedPrefixFeatureGram l x T).det /
      (regularizedPrefixFeatureGram l x 0).det)
    g = Real.log ((1 + l⁻¹ • prefixFeatureGram x T).det) ∧ g ≤ logCost d T l B ∧
      (∑ t ∈ Finset.range T, min ((widthAt l x t)^2) 1) ≤ 2 * logCost d T l B := by
  intro d l B x T hd hl hb g
  letI : NeZero d := ⟨hd.ne'⟩
  refine ⟨congrArg Real.log (normalize_det l x T hl), ?_, ?_⟩
  · unfold g
    rw [Real.log_div (regularizedPrefixFeatureGram_det_pos l hl x T).ne'
      (regularizedPrefixFeatureGram_det_pos l hl x 0).ne', det_regularizedPrefixFeatureGram_zero]
    have hh := det_regularizedPrefixFeatureGram_le_mul_exp_trace_average_log l hl x T
      (B^2) (sq_nonneg _) hb
    simpa only [Fintype.card_fin,logCost] using
      log_det_regularizedPrefixFeatureGram_sub_base_le_of_det_le_mul_exp l hl x T _ hh
  · simp_rw [fun t => width_square l x t hl, min_comm _ (1:ℝ)]
    simpa only [Fintype.card_fin,logCost] using
      sum_range_min_prefix_update_le_two_trace_average_log l hl x T (B^2) (sq_nonneg _) hb

end BanditRLProof.RL.LinUCB
