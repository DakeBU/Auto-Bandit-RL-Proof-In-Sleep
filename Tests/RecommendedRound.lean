import BanditRLProof.RL.RecommendedRound

open BanditRLProof.RL.BellmanRank

namespace Tests.RecommendedRoundCanary

theorem exact_penalty :
    ∃ (e : ℕ → ℕ → Bool → ℝ) (E : ℕ → Bool → Bool → ℝ) (f : ℕ → Bool),
      accurate 1 2 1 e E f ∧
      (∀ j < 2, selfEstimate 1 e f 0 ≤ selfEstimate 1 e f j) ∧
      diagonalSum 1 E (f 0) = diagonalSum 1 E (f 1) + 2 := by
  let e := fun (_ _ : ℕ) (_ : Bool) => (1:ℝ)
  let E := fun (_ : ℕ) (_ g : Bool) => if g then (2:ℝ) else 0
  let f := fun (i : ℕ) => decide (i = 0)
  refine ⟨e,E,f,?_,?_,?_⟩
  · intro t _ h _ g
    cases g <;> norm_num [e,E]
  · exact fun j _ => le_rfl
  · norm_num [diagonalSum,f,E]

theorem one_round (e : ℕ → ℕ → Unit → ℝ) (f : ℕ → Unit) :
    ∃ t, t < 1 ∧ ∀ j < 1, selfEstimate 2 e f t ≤ selfEstimate 2 e f j :=
  (recommended_round 2 1 0 e (fun _ _ _ => 0) f Nat.one_pos).1

end Tests.RecommendedRoundCanary
