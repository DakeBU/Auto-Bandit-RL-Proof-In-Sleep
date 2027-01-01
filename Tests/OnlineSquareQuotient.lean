import BanditRLProof.OnlineSquareQuotient

open scoped NNReal
open BanditRL.OnlineConvex

namespace Tests.OnlineSquareQuotientCanary

theorem zero_value (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    fenchelConjugate (fun x : ℝ => ((b*Real.exp (x^2/(2*a)) : ℝ) : EReal)) 0 = ((-b : ℝ) : EReal) :=
  ((square_quotient a b 0 ha hb).2.2 rfl).2

theorem zero_quotient_fails (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    let w : ℝ := lambertW (a*0^2/b^2).toNNReal
    fenchelConjugate (fun x : ℝ => ((b*Real.exp (x^2/(2*a)) : ℝ) : EReal)) 0 ≠
      ((Real.sqrt a * |(0:ℝ)| * (Real.sqrt w - 1/Real.sqrt w) : ℝ) : EReal) :=
  fun h => (square_quotient a b 0 ha hb).2.1.mp h rfl

end Tests.OnlineSquareQuotientCanary
