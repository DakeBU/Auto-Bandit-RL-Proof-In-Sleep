import BanditRLProof.RL.DatedReturn

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.DatedReturnCanary

theorem last_date {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i)) (s : S) :
    returnAt M 1 π hp 0 s = M.r 0 (s,π 0 s) := by
  obtain ⟨_,hz,he⟩ := dated_return M 1 π hp
  rw [he 0 Nat.one_pos]
  simp [hz]

theorem no_history {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (π : ℕ → S → A) (hp : ∀ i, Measurable (π i))
    (p w : Past S A) (s : S) :
    runV (reverseData M 3) (dated 3 π hp) 2 p s =
      runV (reverseData M 3) (dated 3 π hp) 2 w s := by
  have he := (dated_return M 3 π hp).1 1 (by decide)
  exact congrFun ((he p).trans (he w).symm) s

end Tests.DatedReturnCanary
