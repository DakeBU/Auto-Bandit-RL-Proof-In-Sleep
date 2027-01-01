import BanditRLProof.RL.FactorEnergy
import BanditRLProof.RL.HistorySquares

/-!
Agarwal et al., June 27, 2026. Equation (8.4), p. 106. Bound the squared norm of the
column belonging to any candidate retained on the strict prefix.
-/

open Matrix BanditRLProof.OFUL BanditRLProof.RL.LinUCB
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem survivor_energy :
  ∀ {G : Type*} {d : ℕ} (H T : ℕ) (l ε B C : ℝ) (e : ℕ → ℕ → G → ℝ)
    (E : ℕ → G → G → ℝ) (f : ℕ → G),
    0 < l → accurate H T ε e E f →
    ∀ t ≤ T, ∀ g ∈ survivors H (Real.sqrt T * ε) e t, ∀ h < H,
    ∀ X W : G → EuclideanSpace ℝ (Fin d), factors (E h) X W B C →
      let V := regularizedPrefixFeatureGram l (fun i => (X (f i)).ofLp) t
      (matrixNorm V (W g))^2 ≤ l*C^2 + 4*T*ε^2 := by
  intro G d H T l ε B C e E f hl ha t ht g hg h hh X W hf V
  have hs := history_squares H T ε e E f ha t ht g hg h hh
  simp_rw [hf.2.2.2.2] at hs
  have hx := (factor_energy l (fun i => X (f i)) t (W g) hl).2
  exact hx.le.trans (add_le_add (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (norm_nonneg _) (hf.2.2.2.1 g) 2) hl.le) hs)

end BanditRLProof.RL.BellmanRank
