import BanditRLProof.RL.TabularBonus
import BanditRLProof.RL.StageSelection

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-78.
Compute raw action values backwards and clip the maximum to the remaining horizon.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def tabularV {S A : ℕ} (n : ℕ) (q : Fin S × Fin A → ℝ) (s : Fin S) : ℝ :=
  min (n : ℝ) (envelope q s)

def tabularQ {S A : ℕ} (r b : ℕ → Fin S × Fin A → ℝ) (P : ℕ → Fin S × Fin A → Fin S → ℝ) : ℕ → Fin S × Fin A → ℝ
  | 0, _ => 0
  | n+1, p => r n p + b n p + ∑ z, P n p z * tabularV n (tabularQ r b P n) z

theorem tabular_terminal {S A : ℕ} [NeZero A] (r b : ℕ → Fin S × Fin A → ℝ) (P : ℕ → Fin S × Fin A → Fin S → ℝ) (s : Fin S) :
    tabularV 0 (tabularQ r b P 0) s = 0 := by
  simp [tabularV, envelope, tabularQ]

theorem equation_6_2 {S A : ℕ} (r b : ℕ → Fin S × Fin A → ℝ) (P : ℕ → Fin S × Fin A → Fin S → ℝ)
    (H h : ℕ) (hh : h < H) (p : Fin S × Fin A) :
    tabularQ r b P (H-h) p =
      r (H-h-1) p + b (H-h-1) p +
        ∑ z, P (H-h-1) p z * tabularV (H-h-1) (tabularQ r b P (H-h-1)) z := by
  have he : H - h = H - h - 1 + 1 := by omega
  conv => lhs; rw [he]
  rw [tabularQ]

theorem tabular_value_rule {S A : ℕ} (H h : ℕ) (hh : h ≤ H) (q : Fin S × Fin A → ℝ) (s : Fin S) :
    tabularV (H-h) q s = min ((H:ℝ)-h) (⨆ a, q (s,a)) := by
  simp only [tabularV, envelope, Nat.cast_sub hh]

theorem tabular_value_range {S A : ℕ} [NeZero A] (r b : ℕ → Fin S × Fin A → ℝ) (P : ℕ → Fin S × Fin A → Fin S → ℝ)
    (n : ℕ) (hr : ∀ i < n, ∀ p, 0 ≤ r i p) (hb : ∀ i < n, ∀ p, 0 ≤ b i p)
    (hp : ∀ i < n, ∀ p z, 0 ≤ P i p z) (s : Fin S) :
    tabularV n (tabularQ r b P n) s ∈ Set.Icc 0 (n:ℝ) := by
  induction n generalizing s with
  | zero => simp [tabular_terminal]
  | succ n ih =>
    have hn (p : Fin S × Fin A) : 0 ≤ tabularQ r b P (n+1) p := by
      rw [tabularQ]
      have hi := Nat.lt_succ_self n
      refine add_nonneg (add_nonneg (hr n hi p) (hb n hi p)) (sum_nonneg fun z _ => ?_)
      exact mul_nonneg (hp n hi p z)
        (ih (fun i h => hr i (Nat.lt_succ_of_lt h)) (fun i h => hb i (Nat.lt_succ_of_lt h))
          (fun i h => hp i (Nat.lt_succ_of_lt h)) z).1
    have step := le_ciSup (Set.finite_range (fun a => tabularQ r b P (n+1) (s,a))).bddAbove (0 : Fin A)
    exact ⟨le_min (by positivity) ((hn _).trans step), min_le_left _ _⟩

end BanditRLProof.RL.TabularExploration
