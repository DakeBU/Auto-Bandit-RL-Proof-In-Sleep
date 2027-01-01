import BanditRLProof.RL.OfflineCoverage
open Matrix BanditRLProof.FixedRegression
namespace Tests.CoverageCanary
noncomputable section

def feature (z : Bool) : Fin 1 → ℝ := fun _ => if z then 2 else 1

def rows (_h : ℕ) (_i : Fin 1) := false

def ref : Matrix (Fin 1) (Fin 1) ℝ := (4:ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

theorem reference :
    ref.PosDef ∧ (∀ z, feature z ⬝ᵥ (ref⁻¹ *ᵥ feature z) ≤ 1) ∧
    ref = vecMulVec (feature true) (feature true) := by
  have h : (1 : Matrix (Fin 1) (Fin 1) ℝ).PosDef := Matrix.PosDef.one
  refine ⟨h.smul (by norm_num : (0:ℝ)<4),?_,?_⟩
  · intro z
    letI := invertibleOfNonzero (by norm_num : (4:ℝ) ≠ 0)
    rw [ref,Matrix.inv_smul _ _ (by simp), invOf_eq_inv,inv_one,smul_mulVec,
      one_mulVec,dotProduct_smul,smul_eq_mul]
    cases z <;> norm_num [feature,dotProduct]
  · ext i j
    fin_cases i
    fin_cases j
    norm_num [ref,feature,vecMulVec,Matrix.smul_apply]

theorem exact_moment (h : ℕ) : moment (feature ∘ rows h) = 1 := by
  ext i j
  fin_cases i
  fin_cases j
  rw [moment,Matrix.smul_apply,Matrix.sum_apply]
  norm_num [feature,rows,vecMulVec]

theorem sharp :
    covered feature ref 4 1 rows ∧
    feature true ⬝ᵥ ((moment (feature ∘ rows 0))⁻¹ *ᵥ feature true) = 4 := by
  constructor
  · refine ⟨by norm_num,fun h _ => ?_⟩
    rw [exact_moment,ref,inv_smul_smul₀ (by norm_num : (4:ℝ) ≠ 0),sub_self]
    exact Matrix.PosSemidef.zero
  · rw [exact_moment,inv_one,one_mulVec]
    norm_num [feature,dotProduct]

end
end Tests.CoverageCanary
