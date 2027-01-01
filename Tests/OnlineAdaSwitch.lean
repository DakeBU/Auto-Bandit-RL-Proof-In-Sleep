import BanditRLProof.OnlineAdaSwitch
open Set Finset BanditRL.OnlineGamma BanditRLProof.StochasticGradientBandit
noncomputable section
open BanditRL.OnlineEntropy.KLBoundary
namespace Tests.OnlineAdaSwitchCanary

theorem valid_endpoints :
    ∀ α ∈ ({Real.sqrt (Real.log 2),Real.sqrt (2*Real.log 2)} : Set ℝ),
      0 < α ∧ Real.log 2 ≤ α^2 ∧ α^2 ≤ 2 * Real.log 2 := by
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  intro α h
  rcases h with rfl | h
  · rw [Real.sq_sqrt hl.le]
    exact ⟨Real.sqrt_pos.mpr hl,le_rfl,by linarith⟩
  · rw [Set.mem_singleton_iff.mp h,Real.sq_sqrt (by positivity)]
    exact ⟨by positivity,by linarith,le_rfl⟩

theorem second_play (α : ℝ) (ha : 0 < α) :
    adaPlay α (switchCost true) 1 0 = adaPlay α (switchCost false) 1 0 := by
  rw [switch_response _ α ha,switch_response _ α ha]

theorem gap_symmetry :
    let a := Real.sqrt (Real.log 2)
    let c := Real.sqrt (2 * Real.log 2)
    twoCost false a - twoCost false c = twoCost true c - twoCost true a := by
  intro a c
  obtain ⟨h₁,h₂,h₃,h₄,_⟩ := cost_reversal
  change twoCost false (Real.sqrt (Real.log 2)) - twoCost false (Real.sqrt (2 * Real.log 2)) =
    twoCost true (Real.sqrt (2 * Real.log 2)) - twoCost true (Real.sqrt (Real.log 2))
  rw [h₁,h₂,h₃,h₄]
  norm_num

end Tests.OnlineAdaSwitchCanary
