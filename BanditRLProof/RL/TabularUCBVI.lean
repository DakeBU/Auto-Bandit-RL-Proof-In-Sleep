import BanditRLProof.RL.GeneratedExecution

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-77.
Start from an empty record and bound the expected regret of the constructed planner.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem generated_ucbvi {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ) (δ : ℝ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ) (s₀ : Fin S)
    (hq : ∀ k < K, ∀ i < H, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < K, ∀ i < H, ∀ p, ∑ z, q k i p z = 1) :
    let D := empiricalPolicy M H K δ q
    let r := fun ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) => recordEpisodes s₀ D ω K
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    tableExecution s₀ (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) ∧
    followsModel μ M s₀ H K (fun ω => (r ω).1) (fun ω => (r ω).2) (fun ω => D (r ω).1 (r ω).2) ∧
    (∀ ω, ∀ k < K, greedyEpisode H K δ M (r ω).1 (r ω).2 k (D (r ω).1 (r ω).2 k)) := by
  intro D r μ
  have hr := generated_table (H := H) (K := K) s₀ D
    (fun k _ x a y b hp h hh => empirical_policy_causal M H K δ q k x a y b hp h hh)
  exact ⟨hr,product_follows_model M s₀ _ _ _ hr,
    fun ω k hk => empirical_policy_greedy M H K δ q hq ht _ _ k hk⟩

theorem greedy_table_regret {S A H K : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π)
    (hg : ∀ ω, ∀ k < K, greedyEpisode H K δ M (x ω) (a ω) k (π ω k)) :
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ H K π ≤
      (4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * tabularLog S A H K δ) + δ * ((K:ℝ)*H) := by
  intro μ
  let X := fun (h : ℕ) (p : Fin S × Fin A) (i : ℕ) (ω : (Fin H × (Fin S × Fin A) × Fin K) → Fin S) =>
    if hh : h < H then (if hi : i < K then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀
  obtain ⟨hf,hm,hi,hp,hx⟩ := product_experiment M s₀ x a π hr
  exact regret_on_rows μ M s₀ H K x a π hf δ hH hK hd hu X hm hi hp hx hg

theorem ucbvi_from_empty {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ) (δ : ℝ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ) (s₀ : Fin S)
    (hq : ∀ k < K, ∀ i < H, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < K, ∀ i < H, ∀ p, ∑ z, q k i p z = 1)
    (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    let D := empiricalPolicy M H K δ q
    let r := fun ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) => recordEpisodes s₀ D ω K
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ H K (fun ω => D (r ω).1 (r ω).2) ≤
      (4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * tabularLog S A H K δ) + δ * ((K:ℝ)*H) := by
  intro D r μ
  obtain ⟨hr,_,hg⟩ := generated_ucbvi M H K δ q s₀ hq ht
  exact greedy_table_regret M s₀ δ hH hK hd hu _ _ _ hr hg

end BanditRLProof.RL.TabularExploration
