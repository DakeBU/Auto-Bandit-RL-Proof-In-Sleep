import BanditRLProof.RL.LinUCBRadius

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal
open BanditRLProof.RL.LinUCB

namespace Tests.LinUCBRadiusCanary

theorem below_floor :
    radiusSq 1 (1/10) 1 1 (1/2) 0 < 1 := by
  have h := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 8)
  norm_num [radiusSq]
  linarith

theorem empty_prefix (x : ℕ → Fin 1 → ℝ) (r : ℕ → ℝ) :
    covered (1/100) (radiusSq 1 (1/10) 1 1 (1/2)) x r 1 0 := by
  have h := local_coverage (1/10) 1 1 (1/2) 1 x r 0 0 (by decide)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num [euclideanLength,dotProduct]) (by simp) (by simp)
  have hlog := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)
  have hf := h (by
    simp only [regularizedPrefixFeatureGram_zero]
    norm_num [Matrix.det_fin_one,Matrix.scalar_apply]
    positivity)
  norm_num at hf
  exact hf.2

theorem slack_at_three :
    let x : ℕ → Fin 1 → ℝ := fun _ _ => 1
    let r : ℕ → ℝ := fun _ => 1
    let A := regularizedPrefixFeatureGram 1 x 3
    let V := Matrix.scalar (Fin 1) (1:ℝ)
    let m := finiteHorizonRidgeEstimate V (fun i (_ : Unit) => x i) (fun i (_ : Unit) => r i) 3 ()
    covered 1 (radiusSq 1 1 1 1 (24/25)) x r 0 3 ∧
      Real.sqrt (2 * Real.log (Real.sqrt A.det / Real.sqrt V.det / (24/25))) <
        matrixNorm A (m - 0) := by
  intro x r A V m
  have hA : A = Matrix.scalar (Fin 1) (4:ℝ) := by
    ext i j
    fin_cases i
    fin_cases j
    norm_num [A,x,regularizedPrefixFeatureGram,prefixFeatureGram,Matrix.scalar_apply]
  have hi : A⁻¹ = Matrix.scalar (Fin 1) ((4:ℝ)⁻¹) := by
    rw [hA]
    apply Matrix.inv_eq_right_inv
    rw [← map_mul, mul_inv_cancel₀ (by norm_num : (4:ℝ) ≠ 0), map_one]
  have hm : m = fun _ => 3/4 := by
    change A⁻¹ *ᵥ finiteHorizonResponseVector (fun i (_ : Unit) => x i)
      (fun i (_ : Unit) => r i) 3 () = _
    rw [hi]
    ext j
    fin_cases j
    norm_num [Matrix.mulVec,dotProduct,finiteHorizonResponseVector,Matrix.scalar_apply,x,r]
  have he : (m - 0) ⬝ᵥ (A *ᵥ (m - 0)) = 9/4 := by
    rw [hA,hm]
    norm_num [dotProduct,Matrix.mulVec,Matrix.scalar_apply]
  constructor
  · change (m - 0) ⬝ᵥ (A *ᵥ (m - 0)) ≤ _
    rw [he]
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0:ℝ) < 4)
    have h2 := Real.log_nonneg (by norm_num : (1:ℝ) ≤ 25/6)
    norm_num [radiusSq]
    linarith
  · unfold matrixNorm
    rw [he, hA]
    have h4 : Real.sqrt 4 = 2 := by
      rw [show (4:ℝ) = 2^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]
    apply Real.sqrt_lt_sqrt (by
      apply mul_nonneg (by norm_num)
      apply Real.log_nonneg
      norm_num [V,Matrix.det_fin_one,Matrix.scalar_apply,h4])
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 25/12)
    norm_num [V,Matrix.det_fin_one,Matrix.scalar_apply,h4]
    linarith

end Tests.LinUCBRadiusCanary
