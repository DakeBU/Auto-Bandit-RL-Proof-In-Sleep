import BanditRLProof.OnlineClosedProper
import BanditRLProof.OnlineSubgradientBasic

/-!
Orabona, arXiv 1912.13213v10, Theorem 6.27, p. 74. Global minimality is exactly support by slope zero.
The proof works in any real inner product space, without assuming convexity.
-/

noncomputable section

namespace BanditRL.OnlineConvex

theorem minimum_support :
  ∀ {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (f : E → EReal), SourceProper f → ∀ x : E,
      (IsMinOn f Set.univ x ↔ 0 ∈ SourceSubdifferential f x) := by
  intro E inst ip f _ x
  constructor
  · intro h y
    simpa using h (Set.mem_univ y)
  · intro h y _
    simpa using h y

end BanditRL.OnlineConvex
