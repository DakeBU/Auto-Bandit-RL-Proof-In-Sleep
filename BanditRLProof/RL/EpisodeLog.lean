import BanditRLProof.RL.EmpiricalPolicy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-77.
Generate an episode and append it to a growing record without changing earlier entries.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def recordPath {S A H K : ℕ} (s₀ : Fin S) (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) (π : ℕ → Fin S → Fin A) : ℕ → Fin S
  | 0 => s₀
  | h+1 =>
    let y := recordPath s₀ ω x a k π h
    let p := (y,π h y)
    let i := stageVisits x a h k p
    if hh : h < H then (if hi : i < K then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀

def recordEpisodes {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) :
    ℕ → (ℕ → ℕ → Fin S) × (ℕ → ℕ → Fin A)
  | 0 => (fun _ _ => s₀,fun _ _ => 0)
  | k+1 =>
    let old := recordEpisodes s₀ D ω k
    let π := D old.1 old.2 k
    let y := recordPath s₀ ω old.1 old.2 k π
    (Function.update old.1 k y,Function.update old.2 k (fun h => π h (y h)))

theorem record_path_step {S A H K : ℕ} (s₀ : Fin S) (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (π : ℕ → Fin S → Fin A) (k : Fin K) (h : Fin H) :
    let y := recordPath s₀ ω x a k.val π
    let p := (y h.val,π h.val (y h.val))
    y (h.val+1) = ω (h,p,⟨stageVisits x a h.val k.val p,lt_of_le_of_lt
      (stage_visits_le x a h.val k.val p) k.isLt⟩) := by
  intro y p
  have hn : stageVisits x a h.val k.val p < K :=
    lt_of_le_of_lt (stage_visits_le x a h.val k.val p) k.isLt
  unfold y
  rw [recordPath]
  simp only [h.isLt,dif_pos]
  exact dif_pos hn

theorem earlier_log {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (t j n : ℕ) (hj : j < n) (hn : n ≤ t) :
    let later := recordEpisodes s₀ D ω t
    let early := recordEpisodes s₀ D ω n
    later.1 j = early.1 j ∧ later.2 j = early.2 j := by
  induction t,hn using Nat.le_induction with
  | base => exact ⟨rfl,rfl⟩
  | succ t ht ih =>
    have ne : j ≠ t := (lt_of_lt_of_le hj ht).ne
    dsimp only
    rw [recordEpisodes]
    simp only [Function.update_of_ne ne]
    exact ih

theorem written_episode {S A H K : ℕ} [NeZero A] (s₀ : Fin S)
    (D : (ℕ → ℕ → Fin S) → (ℕ → ℕ → Fin A) → ℕ → ℕ → Fin S → Fin A)
    (ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S)) (k : ℕ) (hk : k < K) :
    let r := recordEpisodes s₀ D ω K
    let old := recordEpisodes s₀ D ω k
    let π := D old.1 old.2 k
    let y := recordPath s₀ ω old.1 old.2 k π
    r.1 k = y ∧ r.2 k = (fun h => π h (y h)) := by
  have same := earlier_log s₀ D ω K k (k+1) (by omega) hk
  rw [recordEpisodes] at same
  simpa only [Function.update_self] using same

end BanditRLProof.RL.TabularExploration
