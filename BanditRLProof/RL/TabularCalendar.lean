import BanditRLProof.RL.TabularRollout

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 78.
Read the backward table in calendar order and select an action by its raw score.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def calendarValue {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) : Fin S → ℝ :=
  tabularV (H-h) (tabularQ (reverseData M H).r b P (H-h))

def calendarAction {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) : Fin S → Fin A :=
  tabularGreedy (tabularQ (reverseData M H).r b P (H-h))

theorem calendar_end {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (s : Fin S) :
    calendarValue M H b P H s = 0 := by
  simpa only [calendarValue, Nat.sub_self] using
    tabular_terminal (reverseData M H).r b P s

theorem calendar_max {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) (s : Fin S) (u : Fin A) :
    tabularQ (reverseData M H).r b P (H-h) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-h) (s,calendarAction M H b P h s) := by
  exact tabular_greedy_max _ s u

theorem calendar_cap {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) (hh : h < H) (s : Fin S) (u : Fin A)
    (hu : ∀ a, tabularQ (reverseData M H).r b P (H-h) (s,a) ≤ tabularQ (reverseData M H).r b P (H-h) (s,u)) :
    calendarValue M H b P h s = min ((H-h : ℕ):ℝ)
      (M.r h (s,u) + b (H-(h+1)) (s,u) +
        ∑ z, P (H-(h+1)) (s,u) z * calendarValue M H b P (h+1) z) := by
  let Q := tabularQ (reverseData M H).r b P
  have he : envelope (Q (H-h)) s = Q (H-h) (s,u) := by
    apply le_antisymm
    · exact ciSup_le hu
    · exact le_ciSup (Set.finite_range (fun a => Q (H-h) (s,a))).bddAbove u
  change min _ (envelope (Q (H-h)) s) = _
  rw [he]
  congr 1
  unfold Q
  rw [show H-h = H-(h+1)+1 by omega, tabularQ]
  simp only [reverseData,show H-1-(H-(h+1)) = h by omega,calendarValue]

end BanditRLProof.RL.TabularExploration
