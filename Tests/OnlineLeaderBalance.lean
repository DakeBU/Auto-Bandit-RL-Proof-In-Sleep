import BanditRLProof.OnlineLeaderBalance
open BanditRL.OnlineLearning.Leader

namespace Tests.LeaderCanary

theorem charge_swap :
    let f := fun (_ : ℕ) (z : ℝ) => z
    let y := fun _ : ℕ => (3:ℝ)
    let u : ℝ := -1
    BanditRL.OnlineLearning.comparatorRegret f y u 1 = 4 := by
  intro f y u
  let ψ := fun (_ : ℕ) (_ : ℝ) => (0:ℝ)
  let x := fun _ : ℕ => (0:ℝ)
  have hx : play ({0} : Set ℝ) ψ (fun i z => (f i z : EReal)) x (1+1) := by
    simp [play,choices,x]
  rw [real_balance f hx]
  norm_num [ψ,f,x,y,u]

end Tests.LeaderCanary
