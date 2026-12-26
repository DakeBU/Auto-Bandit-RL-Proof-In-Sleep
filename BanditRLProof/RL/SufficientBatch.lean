import BanditRLProof.RL.AllocatedError
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. A sufficient integer batch size
for the finite-class radius at the allocated failure probability.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Positive integer batch threshold for a finite family of bounded losses. -/
def sufficientBatch (K : ℝ) (n H T : ℕ) (δ ε : ℝ) : ℕ :=
  max 1 ⌈2 * K^2 * Real.log (2 * n * T * (H:ℝ) / δ) / ε^2⌉₊

theorem sufficient_batch :
  ∀ (K : ℝ) (n H T m : ℕ) (δ ε : ℝ), 0 ≤ K → 0 < n → 0 < H → 0 < T →
    0 < δ → δ < 1 → 0 < ε → sufficientBatch K n H T δ ε ≤ m →
      0 < m ∧ finiteRadius K n m (δ / (T * (H:ℝ))) ≤ ε := by
  intro K n H T m δ ε hk hn hh ht hp hp' he hm
  have h1 : 1 ≤ m := le_trans (le_max_left _ _) hm
  have hm' : 0 < (m:ℝ) := by positivity
  let v := 2 * n * T * (H:ℝ) / δ
  have hv : 1 ≤ v := by
    apply (le_div_iff₀ hp).mpr
    rw [one_mul]
    apply hp'.le.trans
    exact_mod_cast (Nat.succ_le_of_lt (show 0 < 2 * n * T * H by positivity))
  have hlog := Real.log_nonneg hv
  have hb : 2 * K^2 * Real.log v / ε^2 ≤ m :=
    Nat.le_of_ceil_le ((le_max_right _ _).trans hm)
  refine ⟨h1,?_⟩
  rw [(allocated_radius K n H T m δ hh ht hp hp').2.2]
  apply le_of_sq_le_sq _ he.le
  change (K * Real.sqrt (2 * Real.log v / m))^2 ≤ ε^2
  rw [mul_pow,Real.sq_sqrt (by positivity),← mul_div_assoc]
  apply (div_le_iff₀ hm').mpr
  linarith only [(div_le_iff₀ (by positivity : 0 < ε^2)).mp hb]

end BanditRLProof.RL.BellmanRank
