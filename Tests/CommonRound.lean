import BanditRLProof.RL.CommonRound

open BanditRLProof.RL.BellmanRank

namespace Tests.CommonRoundCanary

theorem opposite_stages :
    let u := fun (t h : ℕ) => if t = h then (2:ℝ) else 0
    (∀ h < 2, ∑ t ∈ Finset.range 2, u t h ≤ 2) ∧
      ¬ ∃ t < 2, ∀ h < 2, u t h ≤ 1 := by
  intro u
  constructor
  · intro h hh
    have : h = 0 ∨ h = 1 := by omega
    rcases this with rfl | rfl <;> norm_num [u,Finset.sum_range_succ]
  · rintro ⟨t,ht,h⟩
    have := h t ht
    norm_num [u] at this

theorem signed_costs (u : ℕ → ℕ → ℝ) (h : ∀ i < 3, u 0 i + u 1 i ≤ -2) :
    ∃ t < 2, ∑ i ∈ Finset.range 3, u t i ≤ -3 := by
  have hs := common_round 3 2 (-2) u (by decide)
    (by intro i hi; simpa only [Finset.sum_range_succ,Finset.sum_range_zero,zero_add] using h i hi)
  norm_num at hs ⊢
  exact hs

end Tests.CommonRoundCanary
