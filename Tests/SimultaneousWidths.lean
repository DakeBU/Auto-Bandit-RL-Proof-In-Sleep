import BanditRLProof.RL.SimultaneousWidths

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.SimultaneousWidthsCanary

theorem no_stages (x : ℕ → ℕ → EuclideanSpace ℝ (Fin 1)) :
    ∃ t < 3, ∀ h < 0, (widthAt 1 (fun i => (x h i).ofLp) t)^2 ≤ 0 := by
  obtain ⟨t,ht,_,hs⟩ := simultaneous_widths 0 3 1 2 x (by decide) Nat.one_pos
    zero_lt_one (by simp)
  exact ⟨t,ht,by simpa only [logAverage,Nat.cast_zero,zero_mul,zero_div,Real.exp_zero,
    sub_self] using hs⟩

theorem two_stages :
    Real.exp (logAverage 2 1 2 1 1) - 1 = 2 := by
  unfold logAverage logCost
  norm_num
  rw [Real.exp_log (by norm_num)]
  norm_num

end Tests.SimultaneousWidthsCanary
