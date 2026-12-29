import BanditRLProof.RL.HorizonCounterexample
import Mathlib.Analysis.Complex.ExponentialBounds
open BanditRLProof.StageControl
noncomputable section
namespace Tests.HorizonCanary

theorem concrete : horizonWitness 1 256 := by
  apply witness_of_size
  have h : Real.log 2056 < 8 := by
    apply (Real.log_lt_iff_lt_exp (by norm_num)).mpr
    have he : (27:ℝ)/10 < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
    rw [show (8:ℝ) = (↑(8:ℕ):ℝ) * 1 by norm_num,Real.exp_nat_mul]
    exact lt_trans (by norm_num : (2056:ℝ) < (27/10)^8)
      (pow_lt_pow_left₀ he (by norm_num) (by decide))
  have a : Real.sqrt (Real.log 2056/256) ≤ 3/16 := by
    rw [Real.sqrt_le_iff]
    constructor <;> linarith
  have e : (1:ℝ) * Fintype.card Bool * Fintype.card (Move 256) / (1/4) = 2056 := by
    norm_num [Move]
  rw [e]
  refine ⟨Real.log_pos (by norm_num),by norm_num,?_⟩
  norm_num at a ⊢
  linarith only [a,h]

end Tests.HorizonCanary
