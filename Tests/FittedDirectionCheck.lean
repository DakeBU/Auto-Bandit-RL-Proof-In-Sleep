import BanditRLProof.RL.FittedDirectionCheck
open BanditRLProof.DiscountedRL
noncomputable section
namespace Tests.RLCoverCanary

def e (j i : Fin 3) : ℝ := if j = i then (if i = 0 then -1 else 1) else 0

theorem tight :
    (∃ a b c : Fin 3, ∀ j, |e j a| ≤ 0 → |e j b| ≤ 0 → |e j c| ≤ 0 → |e j j| ≤ 0) ∧
    (∀ a b : Fin 3, ∃ j, |e j a| ≤ 0 ∧ |e j b| ≤ 0 ∧ 0 < |e j j|) := by
  constructor
  · apply cover_three (fun i : Fin 3 => i ≠ 2) (fun i => i.val) (fun _ => 0) e
    · intro i j
      fin_cases i <;> fin_cases j <;> norm_num [e]
      decide
    · intro i j hi hj
      simp only [not_not] at hi hj
      rw [hi,hj]
      simp
  · intro a b
    have h : ∃ j : Fin 3, j ≠ a ∧ j ≠ b := by fin_cases a <;> fin_cases b <;> decide
    obtain ⟨j,hj,hj'⟩ := h
    refine ⟨j,?_⟩
    simp [e,hj,hj']
    split <;> norm_num

end Tests.RLCoverCanary
