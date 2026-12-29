import BanditRLProof.RL.PolicyRate

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.PolicyRateCanary

theorem no_empty_output {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (s : S) (q : Unit → ℕ → S × A → ℝ) (π : Unit → ℕ → S → A)
    (hc : ∀ g, consistent 1 (q g) (π g)) (e : ℕ → ℕ → Unit → ℝ) (r : ℝ) :
    ¬ recommendedValue M s 1 0 q π hc e (fun _ => ()) r := by
  rintro ⟨⟨t,ht,_⟩,_⟩
  exact Nat.not_lt_zero t ht

theorem both_ties {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    (M : Model S A) (s : S) (q : Bool → ℕ → S × A → ℝ) (π : Bool → ℕ → S → A)
    (hc : ∀ g, consistent 1 (q g) (π g)) (r : ℝ)
    (h : recommendedValue M s 1 2 q π hc (fun _ _ _ => 0) (fun i => decide (i = 0)) r) :
    ∀ g, envelope (atStage M 1 0) s - returnAt M 1 (π g) (hc g).1 0 s ≤ r := by
  intro g
  cases g
  · exact h.2 1 ⟨by decide,fun _ _ => le_rfl⟩
  · exact h.2 0 ⟨by decide,fun _ _ => le_rfl⟩

end Tests.PolicyRateCanary
