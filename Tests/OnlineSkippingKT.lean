import BanditRLProof.OnlineSkippingKT

open Finset BanditRL.OnlineKT
noncomputable section
namespace Tests.SkipCanary

def seq (t : ℕ) : ℝ := if t = 1 then 1 else if t = 3 then -1 else 0

theorem idle (u : ℝ) :
    ticks seq 5 = 2 ∧ skipPlay 1 1 seq 2 = -1/2 ∧ skipPlay 1 1 seq 3 = -1/2 ∧
    (∑ t ∈ range 5, seq t * (skipPlay 1 1 seq t - u)) = 1/2 := by
  have h1 : skipPlay 1 1 seq 1 = 0 := by
    rw [skip_update]
    norm_num [sum_range_succ,seq]
  have h2 : skipPlay 1 1 seq 2 = -1/2 := by
    rw [skip_update]
    norm_num [ticks,sum_range_succ,h1,seq]
  have h3 : skipPlay 1 1 seq 3 = -1/2 := by
    rw [skip_update]
    norm_num [ticks,sum_range_succ,h1,seq]
  refine ⟨?_,h2,h3,?_⟩
  · norm_num [ticks,sum_range_succ,seq]
  · norm_num [sum_range_succ,h1,h3,seq]

theorem empty (T : ℕ) (ε L u : ℝ) :
    (∑ t ∈ range T, (0:ℝ) * (skipPlay ε L (fun _ => 0) t - u)) = 0 :=
  skip_empty ε L (fun _ => 0) T u (by simp [ticks])

#print axioms idle
#print axioms empty
end Tests.SkipCanary
end
