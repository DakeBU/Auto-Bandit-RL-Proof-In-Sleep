import BanditRLProof.RL.TabularBonus
import BanditRLProof.RL.GenerativeSampling
import BanditRLProof.RL.StageModel
import BanditRLProof.LeafLemmas

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-77.
Read the next unused successor of a visited row and identify its empirical frequencies.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def readsRows {S A : ℕ} (H K : ℕ) (R : ℕ → Fin S × Fin A → ℕ → Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) : Prop :=
  ∀ h < H, ∀ k < K, x k (h+1) = R h (x k h,a k h) (stageVisits x a h k (x k h,a k h))

def streamWeight {S : ℕ} (y : ℕ → Fin S) (n : ℕ) (z : Fin S) : ℝ :=
  (∑ i ∈ range n, if y i = z then (1:ℝ) else 0) / n

theorem stage_visits_le {S A : ℕ} (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (h k : ℕ) (p : Fin S × Fin A) :
    stageVisits x a h k p ≤ k := by
  exact pullCount_le_time (fun i => (x i h,a i h)) p k

theorem prefix_counts {S A : ℕ} (H K : ℕ) (R : ℕ → Fin S × Fin A → ℕ → Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (hr : readsRows H K R x a) (h k : ℕ) (hh : h < H) (hk : k ≤ K) (p : Fin S × Fin A) (z : Fin S) :
    stageTransitions x a h k p z =
      ∑ i ∈ range (stageVisits x a h k p), if R h p i = z then 1 else 0 := by
  induction k with
  | zero => simp [stageTransitions,stageVisits,pullCount]
  | succ k ih =>
    obtain ⟨hv,ht⟩ := stage_advance x a h k p z
    rw [ht,hv,ih (by omega)]
    by_cases hp : (x k h,a k h) = p
    · have hx := hr h hh k hk
      rw [hp] at hx
      simp only [hp,if_true,sum_range_succ,Prod.mk.injEq,true_and,hx]
    · simp [Prod.mk.injEq,hp]

theorem prefix_rows {S A : ℕ} (H K : ℕ) (R : ℕ → Fin S × Fin A → ℕ → Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (hr : readsRows H K R x a) (h k : ℕ) (hh : h < H) (hk : k < K) (p : Fin S × Fin A)
    (hn : 0 < stageVisits x a h k p) (q : Fin S → ℝ) (z : Fin S) :
    stageModel x a h k p q z = streamWeight (R h p) (stageVisits x a h k p) z := by
  rw [stage_observed x a h k p q hn z,prefix_counts H K R x a hr h k hh hk.le]
  unfold streamWeight
  push_cast
  rfl

theorem stream_fraction {S : ℕ} (y : ℕ → Fin S) (n : ℕ) [NeZero n] (z : Fin S) :
    streamWeight y n z = (DiscountedRL.empiricalRow (fun i : Fin n => y i.val)).real {z} := by
  rw [DiscountedRL.row_fraction,streamWeight]
  rw [Fin.sum_univ_eq_sum_range (fun i => if y i = z then (1:ℝ) else 0)]

end BanditRLProof.RL.TabularExploration
