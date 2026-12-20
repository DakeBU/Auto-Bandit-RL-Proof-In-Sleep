import BanditRLProof.OnlineBinaryBets

open BanditRL.OnlineKT Finset
namespace Tests.BinaryCanary

theorem extreme :
    bestFactor (fun _ => -1) 2 = 4 ∧ fixedFactor (fun _ => -1) 2 1 = 0 ∧
    ktWealth 1 (fun _ => -1) 2 = 3/2 := by
  norm_num [bestFactor,fixedFactor,ktPrefix,ktWealth,sum_range_succ,prod_range_succ]

theorem balanced :
    let c := fun i : ℕ => if i = 0 then (1:ℝ) else -1
    bestFactor c 2 = 1 ∧ ktWealth 1 c 2 = 1/2 := by
  norm_num [bestFactor,fixedFactor,ktPrefix,ktWealth,sum_range_succ,prod_range_succ]

theorem rescale (ε : ℝ) (hp : 0 < ε) :
    Real.log (ε * 4) - (1/2)*Real.log 2 - 1 ≤ Real.log (ktWealth ε (fun _ => -1) 2) := by
  have h := (kt_binary_log ε hp (fun _ => -1) 2 (by decide)
    (fun _ _ => Or.inr rfl)).2.2.2
  rw [extreme.1] at h
  exact_mod_cast h

end Tests.BinaryCanary
