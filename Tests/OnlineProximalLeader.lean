import BanditRLProof.OnlineProximalLeader
open Set Finset BanditRL.OnlineKTRate BanditRL.OnlineConvex
noncomputable section
open BanditRL.OnlineLearning.Leader
namespace Tests.ProxCanary

open BanditRL.OnlineLearning

def slopes (_ : ℕ) : ℝ →L[ℝ] ℝ := (2:ℝ) • ContinuousLinearMap.id ℝ ℝ
def path (i : ℕ) : ℝ := if i = 0 then 0 else if i = 1 then -2 else -3

theorem first_tie :
    (0 : ℝ) ∈ choices univ (centers path) (linear slopes) 0 ∧
    (1 : ℝ) ∈ choices univ (centers path) (linear slopes) 0 := by
  simp [centers_initial]

theorem three_plays : play univ (centers path) (linear slopes) path 3 := by
  intro i hi
  apply (choices_iff_min _ (linear_supported slopes univ 3) hi.le).mpr
  refine ⟨mem_univ _,?_⟩
  intro z _
  interval_cases i
  · simp [centers]
  · simp only [centers,path,sum_range_one,linear,slopes,EReal.toReal_coe,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,Real.norm_eq_abs,
      sq_abs]
    norm_num
    nlinarith [sq_nonneg (z+2)]
  · simp only [centers,path,sum_range_succ,sum_range_zero,linear,slopes,EReal.toReal_coe,
      ContinuousLinearMap.smul_apply,ContinuousLinearMap.id_apply,smul_eq_mul,Real.norm_eq_abs,
      sq_abs]
    norm_num
    nlinarith [sq_nonneg (z+3)]

theorem first_round_tight :
    let R := comparatorRegret (fun i z => slopes i z) path (-2) 1
    let D := centers path 1 (-2)
    let B := ‖slopes 0‖^2/(2*(0+1))
    R = 4 ∧ D = 2 ∧ B = 2 ∧ R = D+B ∧ B < R := by
  norm_num [comparatorRegret,centers,path,slopes,norm_smul,ContinuousLinearMap.norm_id,
    Real.norm_eq_abs]

theorem empty_run :
    comparatorRegret (fun i z => slopes i z) path 1 0 ≤ centers path 0 1 +
      ∑ i ∈ range 0, ‖slopes i‖^2/(2*((i:ℝ)+1)) :=
  centers_regret univ slopes path 0 1 isClosed_univ convex_univ
    (fun _ hi => False.elim (by omega)) (mem_univ _)

end Tests.ProxCanary
