import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
Agarwal et al., June 27, 2026. Theorem 8.6, p. 107. Cancel the round count in the product
of the energy and width estimates before taking square roots.
-/

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem energy_product :
  ∀ (H d T : ℕ) (l C ε L D : ℝ), 0 < T → 0 < ε → 0 ≤ l → l*C^2 ≤ ε^2 →
    0 ≤ D → (T:ℝ)*D ≤ 8 * (H:ℝ) * d * L →
    let U := l*C^2 + 4*T*ε^2
    U ≤ 5*T*ε^2 ∧ (H * Real.sqrt U * Real.sqrt D)^2 ≤
      40 * ε^2 * (d:ℝ) * (H:ℝ)^3 * L := by
  intro H d T l C ε L D ht _ hl hc hd hb U
  have hp : 0 ≤ U := by unfold U; positivity
  have hu : U ≤ 5*T*ε^2 := by
    have h : ε^2 ≤ T*ε^2 := le_mul_of_one_le_left (sq_nonneg _)
      (Nat.one_le_cast.mpr ht)
    unfold U
    linarith
  refine ⟨hu,?_⟩
  rw [mul_pow,mul_pow,Real.sq_sqrt hp,Real.sq_sqrt hd]
  calc
    _ ≤ (H:ℝ)^2 * (5*T*ε^2) * D := by gcongr
    _ = 5 * (H:ℝ)^2 * ε^2 * (T*D) := by ring
    _ ≤ 5 * (H:ℝ)^2 * ε^2 * (8 * (H:ℝ) * d * L) := by gcongr
    _ = _ := by ring

end BanditRLProof.RL.BellmanRank
