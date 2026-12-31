import BanditRLProof.RL.TabularCalendar

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 78.
Keep the signed empirical minus true transition term when comparing two values.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def modelCharge {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) (p : Fin S × Fin A) : ℝ :=
  b (H-(h+1)) p + ((∑ z, P (H-(h+1)) p z * calendarValue M H b P (h+1) z) -
    ∫ z, calendarValue M H b P (h+1) z ∂M.P h p)

theorem charge_last {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) (hl : h+1 = H) (p : Fin S × Fin A) :
    modelCharge M H b P h p = b 0 p := by
  subst H
  simp [modelCharge,calendar_end]

theorem charge_gap {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) (hh : h < H) (s : Fin S) (u : Fin A)
    (hu : ∀ a, tabularQ (reverseData M H).r b P (H-h) (s,a) ≤ tabularQ (reverseData M H).r b P (H-h) (s,u)) :
    calendarValue M H b P h s ≤ M.r h (s,u) + modelCharge M H b P h (s,u) +
      ∫ z, calendarValue M H b P (h+1) z ∂M.P h (s,u) := by
  rw [calendar_cap M H b P h hh s u hu]
  apply le_trans (min_le_right _ _)
  unfold modelCharge
  exact le_of_eq (by ring)

theorem policy_subtract {S A : ℕ} (M : Model (Fin S) (Fin A)) (H : ℕ) (π : ℕ → Fin S → Fin A) (hp : ∀ i, Measurable (π i)) (h : ℕ) (hh : h < H) (s : Fin S)
    (u c : ℝ) (v : Fin S → ℝ)
    (hb : u ≤ M.r h (s,π h s) + c + ∫ z, v z ∂M.P h (s,π h s)) :
    u - RL.BellmanRank.returnAt M H π hp h s ≤ c +
      ∫ z, v z - RL.BellmanRank.returnAt M H π hp (h+1) z ∂M.P h (s,π h s) := by
  rw [(RL.BellmanRank.dated_return M H π hp).2.2 h hh s,
    integral_sub Integrable.of_finite Integrable.of_finite]
  linarith

theorem calendar_step {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (π : ℕ → Fin S → Fin A) (hp : ∀ i, Measurable (π i)) (h : ℕ) (hh : h < H) (s : Fin S)
    (hu : ∀ u, tabularQ (reverseData M H).r b P (H-h) (s,u) ≤ tabularQ (reverseData M H).r b P (H-h) (s,π h s)) :
    calendarValue M H b P h s - RL.BellmanRank.returnAt M H π hp h s ≤ modelCharge M H b P h (s,π h s) +
      ∫ z, calendarValue M H b P (h+1) z - RL.BellmanRank.returnAt M H π hp (h+1) z ∂M.P h (s,π h s) := by
  exact policy_subtract M H π hp h hh s _ _ (calendarValue M H b P (h+1))
    (charge_gap M H b P h hh s (π h s) hu)

end BanditRLProof.RL.TabularExploration
