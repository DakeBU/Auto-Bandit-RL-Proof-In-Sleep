import BanditRLProof.RL.RoundedDesign
open Matrix BanditRLProof.FixedRegression
namespace Tests.RoundCanary

noncomputable def rows : Fin 3 → Fin 2 → ℝ := ![![1,0],![0,1],![0,1]]
noncomputable def weights : Fin 3 → ℝ := ![1/2,1/4,1/4]

theorem planned : validPlan rows Finset.univ weights ∧
    quota Finset.univ weights 2 = 3 := by
  have h : ∑ i, weights i • vecMulVec (rows i) (rows i) = (1/2:ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [Matrix.one_apply, weights, rows, Fin.sum_univ_succ, vecMulVec, vecHead, vecTail]
  constructor
  · unfold validPlan
    rw [h]
    refine ⟨by decide, ?_, ?_, PosDef.one.smul (by norm_num), ?_⟩
    · intro i _
      fin_cases i <;> norm_num [weights]
    · norm_num [weights, Fin.sum_univ_succ]
    · intro i
      fin_cases i <;> norm_num [inv_def, det_fin_two, adjugate_fin_two, Matrix.one_apply,
        rows, dotProduct, mulVec, Fin.sum_univ_succ, vecHead, vecTail]
  · norm_num [quota, Fin.sum_univ_succ, weights]

theorem counts (i : Fin 3) : ⌈(2:ℝ) * weights i⌉₊ = 1 := by
  fin_cases i <;> norm_num [weights]

theorem sharp :
    let y : Fin 3 → ℝ := ![1,0,0]
    let err := ((estimate rows y - 0) ⬝ᵥ rows 0)^2
    err = 2 * (3/2) * loss rows 0 y ∧ 2 * loss rows 0 y < err := by
  have hm : moment rows = !![(1/3:ℝ),0;0,2/3] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      norm_num [moment, rows, Fin.sum_univ_succ, vecMulVec, vecHead, vecTail]
  simp only [loss, estimate, hm]
  norm_num [inv_def, det_fin_two, adjugate_fin_two, cross, rows,
    dotProduct, mulVec, Fin.sum_univ_succ, vecHead, vecTail]

end Tests.RoundCanary
