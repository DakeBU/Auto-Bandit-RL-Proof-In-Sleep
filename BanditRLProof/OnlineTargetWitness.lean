import BanditRLProof.OnlineBracketPrice

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.8, pp. 56–58.
Apply that comparison to a single gradient sequence and comparator, then expose the formula in (5.2).
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
namespace BanditRL.OnlineLower

theorem bracket_witness (P : LinearPolicy (E := ℝ)) (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) (hev : Even T)
    (U L ε : ℝ) (hU : 0 ≤ U) (hL : 0 < L) (he : 0 < ε)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost P g 0 T ≤ ε) :
    ∃ g : ℕ → ℝ, (∀ t < T, |g t| = L) ∧ ∃ u : ℝ, |u| = U ∧
      lowerBracket T U L ε A ≤ ∑ t ∈ range T, g t * (linearRun P g t - u) := by
  obtain ⟨hq,h2,_⟩ := rounded_legal T A ha hu
  have ht : 1 ≤ T := by omega
  obtain ⟨g,hg,u,hu',hr⟩ :=
    discrete_olo_witness P T (roundedBias T A) ht hev hq h2 L ε hL he safe U hU
  exact ⟨g,hg,u,hu',(bracket_price T A ha hu U L ε hU hL he).trans hr⟩

theorem eq_5_2 (P : LinearPolicy (E := ℝ)) (T : ℕ) (A : ℝ) (ha : 1 ≤ A) (hu : A ≤ Real.sqrt T/2) (hev : Even T)
    (U L ε : ℝ) (hU : 0 ≤ U) (hL : 0 < L) (he : 0 < ε)
    (safe : ∀ g : ℕ → ℝ, (∀ i < T, ‖g i‖ ≤ L) → linearCost P g 0 T ≤ ε) :
    ∃ g : ℕ → ℝ, (∀ t < T, |g t| = L) ∧ ∃ u : ℝ, |u| = U ∧
      4*ε * ((Real.sqrt T*U*L/(4*ε)) * (2*targetBias T A/Real.sqrt T) -
        (2*targetBias T A/Real.sqrt T) * Real.exp (2*targetBias T A^2/T)) - 2*U*L + ε ≤
        ∑ t ∈ range T, g t * (linearRun P g t - u) := by
  exact bracket_witness P T A ha hu hev U L ε hU hL he safe

end BanditRL.OnlineLower
