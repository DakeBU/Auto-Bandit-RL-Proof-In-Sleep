import BanditRLProof.OnlineKTCounterexample

open BanditRL.OnlineKT.ScalarWitness BanditRL.OnlineLearning

namespace Tests.OnlineKTWitness

example : g 1 = 1 ∧ g 2 = 1 ∧ g 3 = -Real.sqrt (3/4) ∧ g 354 = 1 ∧ g 355 = -1 := by
  norm_num [g]

example : vPlay 0 = 0 ∧ xPlay 0 = 0 := by
  have h : vPlay 0 = 0 := rfl
  exact ⟨h, by rw [xPlay,h,mul_zero]⟩

example (n : ℕ) : |slopes n| ≤ 1 := (algorithm_violation.2.2.1 n).2

example : ¬ comparatorRegret losses xPlay 100 512 ≤
    100 * (Real.sqrt (Real.log (Real.exp 1 * 100 * 512 + 1)) + 1) * Real.sqrt (2 * 512) + 1 :=
  not_le.mpr algorithm_violation.2.2.2

#print axioms BanditRL.OnlineKT.ScalarWitness.violation
#print axioms BanditRL.OnlineKT.ScalarWitness.algorithm_violation
end Tests.OnlineKTWitness
