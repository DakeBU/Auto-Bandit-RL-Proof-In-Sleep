import BanditRLProof.RL.TabularStagePotential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 79, 80, 84.
Compute the clipped exploration bonus and check the two log factors used in Chapter 6.
-/

open Finset BanditRLProof

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def tabularLog (S A H K : ℕ) (δ : ℝ) : ℝ :=
  Real.log (2 * (S : ℝ) * A * H * K / δ)

def tabularBonus (H h : ℕ) (L : ℝ) (n : ℕ) : ℝ :=
  min ((H - h : ℕ) : ℝ) (2 * H * Real.sqrt (L / (n + 1 : ℝ)))

theorem tabular_log_range (S A H K : ℕ) (δ : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K)
    (hd : 0 < δ) (hu : δ < 1) :
    Real.log 2 ≤ tabularLog S A H K δ ∧
      tabularLog S A H K δ ≤ Real.log (2 * (S : ℝ)^2 * A * H * K / δ) := by
  have s : (1:ℝ) ≤ S := by exact_mod_cast hS
  have a : (1:ℝ) ≤ A := by exact_mod_cast hA
  have h : (1:ℝ) ≤ H := by exact_mod_cast hH
  have k : (1:ℝ) ≤ K := by exact_mod_cast hK
  have hs : (S:ℝ) ≤ (S:ℝ)^2 := by nlinarith
  unfold tabularLog
  constructor
  · apply Real.log_le_log (by norm_num)
    apply (le_div_iff₀ hd).2
    calc
      2 * δ ≤ 2 * 1 * 1 * 1 * 1 := by linarith
      _ ≤ 2 * (S:ℝ) * A * H * K := by gcongr
  · apply Real.log_le_log (by positivity)
    gcongr

theorem equation_6_1 {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K : ℕ) (δ : ℝ) (h k : ℕ) (p : Fin S × Fin A)
    (hh : h < H) (_hk : k < K) (_hd : 0 < δ) (_hu : δ < 1) :
    tabularBonus H h (tabularLog S A H K δ) (stageVisits x a h k p) =
      min ((H : ℝ) - h) (2 * H * Real.sqrt
        (Real.log (2 * (S : ℝ) * A * H * K / δ) / ((stageVisits x a h k p : ℝ) + 1))) := by
  simp only [tabularBonus, tabularLog, Nat.cast_sub hh.le]

theorem tabular_bonus_range (H h : ℕ) (L : ℝ) (n : ℕ) (hh : h ≤ H) :
    0 ≤ tabularBonus H h L n ∧ tabularBonus H h L n ≤ (H : ℝ) - h := by
  unfold tabularBonus
  exact ⟨le_min (by positivity) (by positivity), (min_le_left _ _).trans_eq (Nat.cast_sub hh)⟩

theorem tabular_first_bonus (H h : ℕ) (L : ℝ) (hh : h ≤ H) (hl : Real.log 2 ≤ L) :
    tabularBonus H h L 0 = (H : ℝ) - h := by
  have hs : (1:ℝ)/2 ≤ Real.sqrt L := Real.le_sqrt_of_sq_le (by linarith [Real.log_two_gt_d9])
  simp only [tabularBonus, Nat.cast_sub hh, Nat.cast_zero, zero_add, div_one]
  apply min_eq_left
  nlinarith [Nat.cast_nonneg (α := ℝ) H, Nat.cast_nonneg (α := ℝ) h]

end BanditRLProof.RL.TabularExploration
