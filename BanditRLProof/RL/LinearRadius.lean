import BanditRLProof.RL.LogBatch
import BanditRLProof.RL.QUniform
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
A sufficient batch size for the two-sided estimate with both
approximation errors.
-/

open BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- An explicit sufficient integer batch size for a specified tolerance and per-stage failure budget. -/
def linearBatch (H d : ℕ) (W ε p : ℝ) : ℕ :=
  max ⌈4/ε⌉₊ (logBatch (9*H) (2*d) (1+4*W) ε (Real.log (2/p)))

theorem linear_radius :
  ∀ (H d m : ℕ) (W ε p : ℝ),
    0 ≤ W → 0 < ε → 0 < p → p < 1 → linearBatch H d W ε p ≤ m →
    0 < m ∧ qRadius d m W H p ≤ ε := by
  intro H d m W ε p hw he hp hp' hs
  obtain ⟨ha,hb⟩ := max_le_iff.mp hs
  have hlog := Real.log_nonneg ((one_le_div hp).mpr (show p ≤ 2 by linarith))
  have hW : 1 ≤ 1 + 4*W := le_add_of_nonneg_right (by positivity)
  obtain ⟨hm,hc⟩ := log_batch (9*H) (2*d) (1+4*W) ε (Real.log (2/p)) m
    (by positivity) hW he hlog hb
  have hm1 : 1 ≤ (m:ℝ) := by exact_mod_cast hm
  have htop := Real.log_le_log (by positivity : 0 < 1 + 4*W*m)
    (show 1 + 4*W*m ≤ (1+4*W)*m by linarith)
  have hbot := Real.log_nonneg (show 1 ≤ 1+4*W*m by apply le_add_of_nonneg_right; positivity)
  have h4 : 4/ε ≤ (m:ℝ) := Nat.le_of_ceil_le ha
  have hr : 2/(m:ℝ) ≤ ε/2 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [(div_le_iff₀ he).mp h4]
  refine ⟨hm,?_⟩
  unfold qRadius
  apply le_trans _ (le_of_eq (add_halves ε))
  apply add_le_add _ hr
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  apply (div_le_iff₀ (by positivity : 0 < (m:ℝ))).mpr
  have hu := mul_le_mul_of_nonneg_left htop
    (show 0 ≤ (9*(H:ℝ))^2*(2*d) by positivity)
  have hz : 0 ≤ (H:ℝ)^2 * (2*d*Real.log (1+4*W*m) + Real.log (2/p)) := by positivity
  linarith only [hc,hu,hz]

end BanditRLProof.RL.BellmanRank
