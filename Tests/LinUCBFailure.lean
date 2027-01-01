import BanditRLProof.RL.LinUCBFailure

open MeasureTheory Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB

namespace Tests.LinUCBFailureCanary

theorem start_agrees (s : ℝ) : schedule true s 0 = schedule false s 0 := by
  simp [schedule]

theorem later_differs : schedule true (1/2) 1 < schedule false (1/2) 1 := by
  norm_num [schedule]
  gcongr
  all_goals norm_num

theorem fixed_constant :
    ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧ ∀ pre : Bool, ∃ x, plays pre s x ∧
      allowance 10 s 1 < cumulative x 1 := by
  obtain ⟨s,hs,h1,h⟩ := both_fail 10 (by norm_num)
  refine ⟨s,hs,h1,?_⟩
  intro pre
  obtain ⟨_,_,⟨x,hx⟩,hall,_⟩ := h pre
  obtain ⟨_,he,hl⟩ := hall x hx
  exact ⟨x,hx,by rwa [he]⟩

end Tests.LinUCBFailureCanary
