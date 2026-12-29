import BanditRLProof.OnlineOriginCost

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.7, p. 56.
Bound the current action by testing one worst legal continuation.
-/

open Finset BanditRL.OnlineLearning BanditRL.OnlineLinearization BanditRL.OnlineCombine
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
namespace BanditRL.OnlineOrigin

def probeDirection (L : ℝ) (x : E) : E :=
  (L / ‖x‖) • x

theorem probe_spec (L : ℝ) (hL : 0 < L) (x : E) :
    ‖probeDirection L x‖ ≤ L ∧ inner ℝ (probeDirection L x) x = L * ‖x‖ := by
  by_cases hz : x = 0
  · simp [hz, probeDirection, hL.le]
  have hn : 0 < ‖x‖ := norm_pos_iff.mpr hz
  unfold probeDirection
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hL hn),
    real_inner_smul_left, real_inner_self_eq_norm_sq]
  constructor
  · exact (div_mul_cancel₀ L hn.ne').le
  · field_simp

theorem last_round_cap (A : LinearPolicy (E := E)) (L : ℝ) (hL : 0 < L) (a : ℝ) (t : ℕ)
    (safe : ∀ z : ℕ → E, (∀ i < t+1, ‖z i‖ ≤ L) → linearCost A z 0 (t+1) ≤ a)
    (g : ℕ → E) (hg : ∀ i < t, ‖g i‖ ≤ L) :
    L * ‖linearRun A g t‖ ≤ a - linearCost A g 0 t := by
  let y := probeDirection L (linearRun A g t)
  let z : ℕ → E := fun i => if i < t then g i else y
  have hp : ∀ i < t, z i = g i := fun i hi => if_pos hi
  have hz : ∀ i < t+1, ‖z i‖ ≤ L := by
    intro i _
    by_cases h : i < t
    · rw [hp i h]
      exact hg i h
    · simpa only [z,if_neg h] using (probe_spec L hL (linearRun A g t)).1
  have h := safe z hz
  rw [null_cost, sum_range_succ, ← null_cost, strict_cost A z g t hp, strict_run A z g t hp,
    show z t = y from if_neg (lt_irrefl t), show inner ℝ y (linearRun A g t) =
      L * ‖linearRun A g t‖ from (probe_spec L hL _).2] at h
  linarith

theorem rescale_action (L : ℝ) (hL : 0 < L) (x : E) (w : ℝ) (h : L * ‖x‖ ≤ w) :
    x = w • (w⁻¹ • x) ∧ ‖w⁻¹ • x‖ ≤ 1/L := by
  have hw : 0 ≤ w := (mul_nonneg hL.le (norm_nonneg _)).trans h
  rcases hw.eq_or_lt with hz | hp
  · subst w
    have hx : x = 0 := norm_eq_zero.mp (le_antisymm
      (nonpos_of_mul_nonpos_right h hL) (norm_nonneg x))
    simp [hx, hL.le]
  rw [smul_smul, mul_inv_cancel₀ hp.ne', one_smul, norm_smul,
    Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hp), ← div_eq_inv_mul]
  exact ⟨rfl, (div_le_div_iff₀ hp hL).2 (by simpa [mul_comm] using h)⟩

end BanditRL.OnlineOrigin
