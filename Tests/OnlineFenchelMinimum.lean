import BanditRLProof.OnlineFenchelMinimum

open BanditRL.OnlineConvex

namespace Tests.OnlineFenchelMinimumCanary

theorem disconnected_minimum :
    let f := fun x : ℝ => if x = 1 ∨ x = -1 then (0 : EReal) else ⊤
    0 ∈ SourceSubdifferential f 1 ∧ 0 ∉ SourceSubdifferential f 0 := by
  intro f
  have hf : SourceProper f := by
    refine ⟨?_,1,0,by simp [f]⟩
    intro x
    unfold f
    split <;> simp
  rw [← minimum_support f hf,← minimum_support f hf]
  constructor
  · intro x _
    simp [f]
    split <;> simp
  · intro h
    have hh := h (Set.mem_univ 1)
    norm_num [f] at hh

theorem no_minimum (x : ℝ) : 0 ∉ SourceSubdifferential (fun y : ℝ => (y:EReal)) x := by
  have hf : SourceProper (fun y : ℝ => (y:EReal)) := ⟨EReal.coe_ne_bot,0,0,rfl⟩
  rw [← minimum_support _ hf]
  intro h
  have hh := EReal.coe_le_coe_iff.mp (h (Set.mem_univ (x-1)))
  linarith

end Tests.OnlineFenchelMinimumCanary
