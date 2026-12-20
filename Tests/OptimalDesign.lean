import BanditRLProof.RL.OptimalDesign
open MeasureTheory Matrix BanditRLProof.ExperimentDesign
namespace Tests.DesignCanary

theorem truncation (n : ℕ) :
    (∀ i ≤ n, sample i ^ 2 / (∫ j, sample j ^ 2 ∂Measure.dirac n) ≤ 1) ∧
    1 < sample (n+1) ^ 2 / (∫ j, sample j ^ 2 ∂Measure.dirac n) := by
  have h := no_design.1
  simp only [integral_dirac]
  have hp := pow_pos (h n).1 2
  constructor
  · intro i hi
    apply (div_le_one hp).mpr
    apply pow_le_pow_left₀ (h i).1.le
    exact sub_le_sub_left (one_div_le_one_div_of_le (by positivity)
      (add_le_add_left (Nat.cast_le.mpr hi) 2)) _
  · apply (one_lt_div hp).mpr
    apply pow_lt_pow_left₀ _ (h n).1.le (by decide)
    unfold sample
    push_cast
    exact sub_lt_sub_left (one_div_lt_one_div_of_lt (by positivity) (by linarith)) _

theorem full_triangle :
    let v : Fin 3 → Fin 2 → ℝ := ![![1,0], ![0,1], ![1,1]]
    let M := ∑ i, (1/3:ℝ) • vecMulVec (v i) (v i)
    M.det = 1/3 ∧ ∀ i, v i ⬝ᵥ (M⁻¹ *ᵥ v i) = 2 := by
  intro v M
  have hm : M = !![(2/3:ℝ),1/3;1/3,2/3] := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [M, v, Fin.sum_univ_succ, vecMulVec, vecHead, vecTail]
  rw [hm]
  constructor
  · norm_num [det_fin_two]
  · intro i
    fin_cases i <;> norm_num [v, inv_def, det_fin_two, adjugate_fin_two, dotProduct,
      mulVec, Fin.sum_univ_succ]

end Tests.DesignCanary
