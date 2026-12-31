import BanditRLProof.RL.TabularComparison

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-78.
Prove optimism for the empirical recursion using the optimal-value error event in Lemma 6.3.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem optimistic_backup {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (H i : ℕ) (hi : i < H) (L : ℝ) (hl : Real.log 2 ≤ L)
    (p : Fin S × Fin A) (n : ℕ) (w v : Fin S → ℝ)
    (hw : ∀ z, 0 ≤ w z) (hv : ∀ z, envelope (bell M i) z ≤ v z)
    (he : 0 < n → |(∑ z, w z * envelope (bell M i) z) -
        ∫ z, envelope (bell M i) z ∂M.P i p| ≤ H * Real.sqrt (L / (n:ℝ))) :
    bell M (i+1) p ≤ M.r i p + tabularBonus H (H-(i+1)) L n + ∑ z, w z * v z := by
  have reg := countable_actions M H
  have lo (z : Fin S) := (envelope_bounds
    (bell_bounds M reg i hi.le) z).1.1
  have step : ((H:ℝ) - ↑(H - (i+1))) = ↑(i+1:ℕ) := by
    rw [Nat.cast_sub hi]
    ring
  apply local_optimism H (H-(i+1)) n L (M.r i p)
    (∑ z, w z * envelope (bell M i) z) _ _ (Nat.sub_le _ _) hl (M.bounds i p).1
    (sum_nonneg fun z _ => mul_nonneg (hw z) ((lo z).trans (hv z)))
  · rw [step]
    exact (bell_bounds M reg (i+1) hi p).2
  · exact sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hv z) (hw z)
  · intro hn
    have h := (abs_le.mp (he hn)).1
    rw [bell]
    linarith

theorem optimistic_table {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (H : ℕ) (L : ℝ) (hl : Real.log 2 ≤ L)
    (N : ℕ → Fin S × Fin A → ℕ) (P : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hp : ∀ i < H, ∀ p z, 0 ≤ P i p z)
    (hE : ∀ i < H, ∀ p, 0 < N i p →
      |(∑ z, P i p z * envelope (bell M i) z) -
        ∫ z, envelope (bell M i) z ∂M.P i p| ≤
        H * Real.sqrt (L / (N i p : ℝ)))
    (n : ℕ) (hn : n ≤ H) (s : Fin S) :
    envelope (bell M n) s ≤
      tabularV n (tabularQ M.r (fun i p => tabularBonus H (H-(i+1)) L (N i p)) P n) s := by
  induction n generalizing s with
  | zero => simp [tabular_terminal, bell, envelope]
  | succ n ih =>
    apply optimistic_max
    · exact fun p => (bell_bounds M (countable_actions M H) (n+1) hn p).2
    intro p
    rw [tabularQ]
    exact optimistic_backup M H n hn L hl p (N n p) _ _ (hp n hn p)
      (ih (Nat.le_of_succ_le hn)) (hE n hn p)

theorem lemma_6_4 {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    (∀ i < H, ∀ p, 0 < N i p →
      |(∑ z, P i p z * envelope (bell M i) z) -
        ∫ z, envelope (bell M i) z ∂M.P i p| ≤
        H * Real.sqrt (L / (N i p : ℝ))) →
      ∀ h ≤ H, ∀ s, envelope (bell M (H-h)) s ≤
        tabularV (H-h) (tabularQ M.r (fun i p => tabularBonus H (H-(i+1)) L (N i p)) P (H-h)) s := by
  intro L N P he h _hh s
  have hl := (tabular_log_range S A H K δ (Nat.zero_lt_of_lt (x 0 0).isLt)
    (Nat.zero_lt_of_lt (a 0 0).isLt) hH (Nat.zero_lt_of_lt hk) hd hu).1
  have hp (i : ℕ) (hi : i < H) (p : Fin S × Fin A) : ∀ z, 0 ≤ P i p z :=
    (stage_stochastic x a (H-(i+1)) k p (q i p) (hq i hi p) (ht i hi p)).1
  exact optimistic_table M H L hl N P hp he (H-h) (Nat.sub_le _ _) s

end BanditRLProof.RL.TabularExploration
