import BanditRLProof.OnlinePacedBetting
open BanditRL.OnlineExperts BanditRL.OnlineKT Finset
noncomputable section
namespace Tests.PaceCanary

def balanced (j : ℕ) : ℝ := if j % 2 = 0 then 1 else -1

theorem four_rounds :
    ktPrefix balanced 4 = 0 ∧
    fraction 1 balanced 1 = 1/6 ∧ fraction 1 balanced 3 = 1/10 ∧
    growth 1 balanced 4 = 3/4 ∧ betBank (paced 1) 2 balanced 4 = 3/2 := by
  rw [pace_bank]
  norm_num [growth,fraction,ktPrefix,balanced,prod_range_succ,sum_range_succ]

def horizonBound (T D : ℝ) := Real.sqrt (20*T*(D+1))
def ktBound (T D : ℝ) := Real.sqrt (8*T*(D+Real.log T/2+1))

theorem crossover (T D : ℝ) (ht : 1 ≤ T) (hd : 0 ≤ D) :
    horizonBound T D ≤ ktBound T D ↔ 3*(D+1) ≤ Real.log T := by
  have hp : 0 < T := by linarith
  have hn := Real.log_nonneg ht
  have hb : 0 ≤ 8*T*(D+Real.log T/2+1) := by positivity
  unfold horizonBound ktBound
  constructor
  · intro h
    by_contra! h'
    exact (not_lt_of_ge h) (Real.sqrt_lt_sqrt hb (by nlinarith [mul_pos hp (sub_pos.mpr h')]))
  · intro h
    exact Real.sqrt_le_sqrt (by nlinarith [mul_nonneg hp.le (sub_nonneg.mpr h)])

theorem two_horizons :
    ktBound 64 (Real.log 2) < horizonBound 64 (Real.log 2) ∧
    horizonBound 1024 (Real.log 2) < ktBound 1024 (Real.log 2) := by
  have hp := Real.log_nonneg (show (1:ℝ) ≤ 2 by norm_num)
  constructor
  · rw [← not_le,crossover _ _ (by norm_num) hp]
    rw [show (64:ℝ) = 2^6 by norm_num,Real.log_pow]
    push_cast
    linarith [Real.log_lt_sub_one_of_pos (show (0:ℝ) < 2 by norm_num) (by norm_num)]
  · have h := Real.log_le_sub_one_of_pos (show (0:ℝ) < 2⁻¹ by norm_num)
    rw [Real.log_inv] at h
    unfold horizonBound ktBound
    apply Real.sqrt_lt_sqrt (by positivity)
    rw [show (1024:ℝ) = 2^10 by norm_num,Real.log_pow]
    push_cast
    linarith

#print axioms four_rounds
#print axioms crossover
#print axioms two_horizons
end Tests.PaceCanary
