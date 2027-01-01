import BanditRLProof.RL.FactorEnergy

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 106. The logarithmic width sum equals the
log determinant ratio and obeys the trace bound for each stage.
-/

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem stage_potential :
  ∀ {d : ℕ} (l B : ℝ) (x : ℕ → EuclideanSpace ℝ (Fin d)) (T : ℕ),
    0 < d → 0 < l → (∀ t < T, ‖x t‖ ≤ B) →
    let z := fun i => (x i).ofLp
    let V := regularizedPrefixFeatureGram l z
    let a := Real.log ((V T).det / (V 0).det)
    (∑ t ∈ Finset.range T, Real.log (1 + (widthAt l z t)^2)) = a ∧
      a ≤ logCost d T l B := by
  intro d l B x T hd hl hb z V a
  have hz (t : ℕ) (ht : t < T) : z t ⬝ᵥ z t ≤ B^2 := by
    simpa only [z,← real_inner_self_eq_norm_sq,EuclideanSpace.inner_eq_star_dotProduct,
      star_trivial] using pow_le_pow_left₀ (norm_nonneg _) (hb t ht) 2
  refine ⟨?_,(potential l B z T hd hl hz).2.1⟩
  unfold a V
  rw [Real.log_div (regularizedPrefixFeatureGram_det_pos l hl z T).ne'
    (regularizedPrefixFeatureGram_det_pos l hl z 0).ne']
  simp_rw [fun t => width_square l z t hl]
  exact sum_range_log_regularizedPrefixFeatureGram_update_factor_eq_log_det_ratio l hl z T

end BanditRLProof.RL.BellmanRank
