import BanditRLProof.RL.TunedLogarithm

open BanditRLProof.RL.BellmanRank

namespace Tests.TunedLogarithmCanary

theorem substituted_ratio :
    let T := rankRounds 1 1 1 1 1
    Real.log (1 + (T:ℝ)/rankRidge 1 1 1) = Real.log (1 + (T:ℝ)*2) := by
  intro T
  simpa [rankRatio,one_add_one_eq_two] using
    (tuned_logarithm 1 1 1 1 1 Nat.one_pos Nat.one_pos le_rfl le_rfl zero_lt_one).1

theorem smaller_argument : Real.log 9 ≤ 4 :=
  (Real.log_le_log (by norm_num) (by norm_num : (9:ℝ) ≤ 10)).trans log_ten_bound

end Tests.TunedLogarithmCanary
