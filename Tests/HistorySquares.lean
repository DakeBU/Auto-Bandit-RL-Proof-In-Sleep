import BanditRLProof.RL.HistorySquares

open BanditRLProof.RL.BellmanRank

namespace Tests.HistorySquaresCanary

theorem tight_transfer : (2:ℝ)^2 = 2*1^2 + 2*1^2 ∧ |(1:ℝ)-2| ≤ 1 := by norm_num

theorem full_prefix :
    let E := fun (_ : ℕ) (_ _ : Unit) => (2:ℝ)
    let e := fun (_ _ : ℕ) (_ : Unit) => (1:ℝ)
    let f := fun (_ : ℕ) => ()
    () ∈ survivors 1 (Real.sqrt 2 * 1) e 2 ∧ accurate 1 2 1 e E f ∧
      (∑ i ∈ Finset.range 2, (E 0 (f i) ())^2) = 4 * 2 * (1:ℝ)^2 := by
  intro E e f
  refine ⟨?_,?_,?_⟩
  · intro h _
    rw [mul_one,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    norm_num [e]
  · intro t _ h _ g
    norm_num [e,E]
  · norm_num [E]

end Tests.HistorySquaresCanary
