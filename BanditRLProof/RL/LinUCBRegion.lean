import BanditRLProof.RL.LinUCBRule

/-!
Agarwal et al., June 27, 2026, Sections 5.2–5.3.1, pp. 68–70. Projection bound and attained maximum over the full ellipsoid.
The fixed-direction support formula includes a zero direction or a zero radius.
-/

open MeasureTheory Matrix BanditRLProof.OFUL

noncomputable section

namespace BanditRLProof.RL.LinUCB

/-- Confidence ellipsoid in Equation (5.1). The radius parameter b is squared. -/
def region {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ) (m : Fin d → ℝ) (b : ℝ) :
    Set (Fin d → ℝ) :=
  {u | (m-u) ⬝ᵥ (V *ᵥ (m-u)) ≤ b}

theorem band :
  ∀ {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ), V.PosDef →
    ∀ (m u x : Fin d → ℝ) (b : ℝ), u ∈ region V m b →
      |(u-m) ⬝ᵥ x| ≤ Real.sqrt b * confidenceWidth V x := by
  intro d V hp m u x b hu
  have hm : matrixNorm V (m-u) ≤ Real.sqrt b := Real.sqrt_le_sqrt hu
  have h := (abs_dotProduct_le_matrixNorm_mul_confidenceWidth V hp (m-u) x).trans
    (mul_le_mul_of_nonneg_right hm (show 0 ≤ confidenceWidth V x from Real.sqrt_nonneg _))
  rw [sub_dotProduct,abs_sub_comm,← sub_dotProduct] at h
  exact h

theorem attain :
  ∀ {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ), V.PosDef →
    ∀ (m x : Fin d → ℝ) (b : ℝ), 0 ≤ b →
      IsGreatest ((fun u => u ⬝ᵥ x) '' region V m b)
        (optimisticScore m V (Real.sqrt b) x) := by
  intro d V hp m x b hb
  let w := confidenceWidth V x
  let v := V⁻¹ *ᵥ x
  have hw : w^2 = x ⬝ᵥ v := matrixNorm_sq V⁻¹ hp.inv x
  have hc : V *ᵥ v = x := posDef_mulVec_nonsingInv_mulVec V hp x
  have hv : v ⬝ᵥ x = w^2 := by rw [dotProduct_comm, hw]
  change IsGreatest _ (m ⬝ᵥ x + Real.sqrt b * w)
  constructor
  · by_cases hz : w = 0
    · refine ⟨m,?_,by simp [hz]⟩
      simpa [region] using hb
    let c := Real.sqrt b / w
    have he : c*w = Real.sqrt b := div_mul_cancel₀ _ hz
    refine ⟨m + c • v, ?_, ?_⟩
    · change (m-(m+c • v)) ⬝ᵥ (V *ᵥ (m-(m+c • v))) ≤ b
      rw [show m-(m+c • v) = -(c • v) by abel, Matrix.mulVec_neg, Matrix.mulVec_smul,
        hc, neg_dotProduct, dotProduct_neg, neg_neg, smul_dotProduct, dotProduct_smul,
        smul_eq_mul, smul_eq_mul, hv]
      calc
        _ = (c*w)^2 := by ring
        _ ≤ b := by rw [he, Real.sq_sqrt hb]
    · change (m + c • v) ⬝ᵥ x = _
      rw [add_dotProduct, smul_dotProduct, smul_eq_mul, hv, ← he]
      ring
  · rintro _ ⟨u,hu,rfl⟩
    have h := (le_abs_self _).trans (band V hp m u x b hu)
    rw [sub_dotProduct] at h
    exact sub_le_iff_le_add'.mp h

end BanditRLProof.RL.LinUCB
