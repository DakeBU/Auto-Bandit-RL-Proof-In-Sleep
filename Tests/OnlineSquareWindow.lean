import BanditRLProof.OnlineSquareWindow

open scoped NNReal
open BanditRL.OnlineConvex

namespace Tests.OnlineSquareWindowCanary

theorem zero_window (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let v := fenchelConjugate (fun x : ℝ => ((b*Real.exp (x^2/(2*a)) : ℝ) : EReal)) 0
    ((-b : ℝ) : EReal) ≤ v ∧ v ≤ ((-b : ℝ) : EReal) := by
  simpa using square_window a b 0 ha hb

theorem unit_window :
    let v := fenchelConjugate (fun x : ℝ => (Real.exp (x^2/2) : EReal)) 1
    ((Real.sqrt (6321/10000 * Real.log 2) - 1 - 1 : ℝ) : EReal) ≤ v ∧
      v ≤ ((Real.sqrt (Real.log 2) - 1 : ℝ) : EReal) := by
  simpa [one_add_one_eq_two] using square_window 1 1 1 one_pos one_pos

end Tests.OnlineSquareWindowCanary
