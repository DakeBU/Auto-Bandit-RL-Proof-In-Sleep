import BanditRLProof.RL.TabularGreedy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-78.
Compare the bonus to the positive-count error radius and use the cap on the other branch.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem positive_radius (H n : ℕ) (L : ℝ) (hn : 0 < n) (hl : 0 ≤ L) :
    (H:ℝ) * Real.sqrt (L / (n:ℝ)) ≤ 2 * H * Real.sqrt (L / ((n:ℝ) + 1)) := by
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0:ℝ) < n := by linarith
  have hs : Real.sqrt (L / (n:ℝ)) ≤ 2 * Real.sqrt (L / ((n:ℝ) + 1)) := by
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), ← mul_div_assoc]
    rw [div_le_div_iff₀ hn0 (by positivity)]
    nlinarith
  apply (mul_le_mul_of_nonneg_left hs (Nat.cast_nonneg H)).trans
  exact le_of_eq (by ring)

theorem capped_radius (H h n : ℕ) (L : ℝ) (hh : h ≤ H) (hl : Real.log 2 ≤ L) :
    (H:ℝ) - h ≤ tabularBonus H h L n ∨
      (0 < n ∧ (H:ℝ) * Real.sqrt (L / (n:ℝ)) ≤ tabularBonus H h L n) := by
  by_cases he : n = 0
  · subst n
    exact Or.inl (tabular_first_bonus H h L hh hl).ge
  have hn := Nat.pos_of_ne_zero he
  rw [tabularBonus, Nat.cast_sub hh]
  rcases le_total ((H:ℝ)-h) (2 * H * Real.sqrt (L / ((n:ℝ)+1))) with h₁ | h₂
  · exact Or.inl (le_min le_rfl h₁)
  rw [min_eq_right h₂]
  exact Or.inr ⟨hn, positive_radius H n L hn ((Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hl)⟩

theorem local_optimism (H h n : ℕ) (L r y z u : ℝ)
    (hh : h ≤ H) (hl : Real.log 2 ≤ L) (hr : 0 ≤ r) (hz : 0 ≤ z)
    (hu : u ≤ (H:ℝ) - h) (hy : y ≤ z)
    (he : 0 < n → u ≤ r + y + H * Real.sqrt (L / (n:ℝ))) :
    u ≤ r + tabularBonus H h L n + z := by
  rcases capped_radius H h n L hh hl with ha | ⟨hn,ha⟩
  · linarith
  · linarith [he hn]

theorem optimistic_max {S A : ℕ} [NeZero A] (n : ℕ) (u q : Fin S × Fin A → ℝ)
    (hu : ∀ p, u p ≤ (n:ℝ)) (hq : ∀ p, u p ≤ q p) (s : Fin S) :
    envelope u s ≤ tabularV n q s := by
  refine le_min (ciSup_le fun a => hu (s,a)) (ciSup_le fun a => ?_)
  exact (hq (s,a)).trans (le_ciSup (Set.finite_range (fun t => q (s,t))).bddAbove a)

end BanditRLProof.RL.TabularExploration
