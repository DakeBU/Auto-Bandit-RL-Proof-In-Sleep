import BanditRLProof.OnlineRateComparison

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Produce a single gradient sequence and comparator for the stated finite lower bound.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineConvex
open scoped NNReal
noncomputable section
namespace BanditRL.OnlineLower

theorem finite_rate_witness (P : LinearPolicy (E := ℝ)) (T : ℕ) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε)
    (ha : 1 ≤ biasLevel T U L ε) (hu : biasLevel T U L ε ≤ Real.sqrt T/2) (hev : Even T)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost P g 0 T ≤ ε) :
    ∃ g : ℕ → ℝ, (∀ t < T, |g t| = L) ∧ ∃ u : ℝ, |u| = U ∧
      unconstrainedRate T U L ε ≤ ∑ t ∈ range T, g t * (linearRun P g t - u) := by
  obtain ⟨g,hg,u,hu',hr⟩ :=
    bracket_witness P T (biasLevel T U L ε) ha hu hev U L ε hU.le hL he safe
  exact ⟨g,hg,u,hu',(unconstrained_rate_le T U L ε hU hL he ha hu).trans hr⟩

theorem theorem_5_8_finite (P : LinearPolicy (E := ℝ)) (T : ℕ) (hev : Even T) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε)
    (ha : 1 ≤ (lambertW (Real.sqrt (Real.exp 1*T)*U*L/(8*ε)).toNNReal : ℝ)) (hu : (lambertW (Real.sqrt (Real.exp 1*T)*U*L/(8*ε)).toNNReal : ℝ) ≤ Real.sqrt T/2)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost P g 0 T ≤ ε) :
    ∃ g : ℕ → ℝ, (∀ t < T, |g t| ≤ L) ∧ ∃ u : ℝ, |u| = U ∧
      U*L*Real.sqrt T * (Real.sqrt (2*(lambertW (Real.sqrt T*U*L/(5*ε)).toNNReal : ℝ))-1) - 2*U*L + ε ≤
        ∑ t ∈ range T, g t * (linearRun P g t - u) := by
  obtain ⟨g,hg,u,hu',hr⟩ := finite_rate_witness P T U L ε hU hL he ha hu hev safe
  exact ⟨g,fun t ht => (hg t ht).le,u,hu',hr⟩

end BanditRL.OnlineLower
