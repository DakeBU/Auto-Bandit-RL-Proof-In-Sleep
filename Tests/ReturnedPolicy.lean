import BanditRLProof.RL.ReturnedPolicy

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.ReturnedPolicyCanary

theorem exact_comparator (M : Model Unit Unit) (q : Bool → ℕ → Unit × Unit → ℝ)
    (π : Bool → ℕ → Unit → Unit) (b : Bool) (hc : ∀ g, consistent 1 (q g) (π g))
    (hz : realizes M 1 (q true)) (hr : modeRank b M () 1 1 q π)
    (e : ℕ → ℕ → Bool → ℝ) (f : ℕ → Bool) (hf : f 1 = true)
    (ha : accurate 1 2 0 e (modeError b M () 1 q π) f)
    (ho : ∀ t < 2, optimistic 1 0 (fun g => predicted 1 (q g) 0 ()) e t (f t))
    (ht : ∀ j < 2, selfEstimate 1 e f 0 ≤ selfEstimate 1 e f j) :
    envelope (atStage M 1 0) () ≤ returnAt M 1 (π (f 0)) (hc (f 0)).1 0 () := by
  have hh := (returned_policy b M () 1 2 1 0 q π f e true hc Nat.one_pos (by decide)
    hz hr ha (by simpa using ho)).2 0 ⟨by decide,ht⟩ 1 (by decide)
  rw [hf,diagonalSum,Finset.sum_range_one,mode_zero b M () (q := q) (π := π)
    (z := true) (hc true) hz 0 Nat.one_pos true] at hh
  simpa [sub_nonpos] using hh

theorem tied_minima (e : ℕ → ℕ → Bool → ℝ) (f : ℕ → Bool)
    (ht : selfEstimate 1 e f 0 = selfEstimate 1 e f 1) :
    ∀ t < 2, ∀ j < 2, selfEstimate 1 e f t ≤ selfEstimate 1 e f j := by
  intro t h j k
  have ht' : t = 0 ∨ t = 1 := by omega
  have hj : j = 0 ∨ j = 1 := by omega
  rcases ht' with rfl | rfl <;> rcases hj with rfl | rfl <;> simp [ht]

end Tests.ReturnedPolicyCanary
