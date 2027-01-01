import BanditRLProof.RL.RefinedOccupancy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80, 84.
Prove Theorem 6.7 with an explicit universal constant for the generated learner and give the tuned bound.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem refined_regret_on_rows {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows H K (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < K, greedyEpisode H K δ M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ H K π ≤
      (16 * Real.exp 1) * refinedScale S A H K δ + δ * ((K:ℝ)*H) := by
  obtain ⟨E,hE,hb,he⟩ :=
    refined_event H K δ M s₀ μ X (Fin.pos s₀) hH hK hd hu hm hi hp
  apply refined_comparison μ M s₀ H K x a π hr δ hH hK hd hu E hE hb
  intro ω hw k hk
  exact he ω hw (x ω) (a ω) (hx ω) k hk (π ω k) (hg ω k hk)

theorem refined_table_regret {S A H K : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π)
    (hg : ∀ ω, ∀ k < K, greedyEpisode H K δ M (x ω) (a ω) k (π ω k)) :
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ H K π ≤
      (16 * Real.exp 1) * refinedScale S A H K δ + δ * ((K:ℝ)*H) := by
  intro μ
  let X := fun (h : ℕ) (p : Fin S × Fin A) (i : ℕ) (ω : (Fin H × (Fin S × Fin A) × Fin K) → Fin S) =>
    if hh : h < H then (if hi : i < K then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀
  obtain ⟨hf,hm,hi,hp,hx⟩ := product_experiment M s₀ x a π hr
  exact refined_regret_on_rows μ M s₀ H K x a π hf δ hH hK hd hu X hm hi hp hx hg

theorem theorem_6_7 {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ) (δ : ℝ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ) (s₀ : Fin S)
    (hq : ∀ k < K, ∀ i < H, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < K, ∀ i < H, ∀ p, ∑ z, q k i p z = 1)
    (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    let D := empiricalPolicy M H K δ q
    let r := fun ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) => recordEpisodes s₀ D ω K
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ H K (fun ω => D (r ω).1 (r ω).2) ≤
      (16 * Real.exp 1) * refinedScale S A H K δ + δ * ((K:ℝ)*H) := by
  intro D r μ
  obtain ⟨hr,_,hg⟩ := generated_ucbvi M H K δ q s₀ hq ht
  exact refined_table_regret M s₀ δ hH hK hd hu _ _ _ hr hg

theorem tuned_ucbvi {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H K : ℕ)
    (q : ℕ → ℕ → Fin S × Fin A → Fin S → ℝ) (s₀ : Fin S)
    (hq : ∀ k < K, ∀ i < H, ∀ p z, 0 ≤ q k i p z)
    (ht : ∀ k < K, ∀ i < H, ∀ p, ∑ z, q k i p z = 1)
    (h : 1 < K * H) :
    let D := empiricalPolicy M H K (1 / ((K:ℝ)*H)) q
    let r := fun ω : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) => recordEpisodes s₀ D ω K
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    expectedRegret μ M s₀ H K (fun ω => D (r ω).1 (r ω).2) ≤
      (16 * Real.exp 1) * refinedScale S A H K (1 / ((K:ℝ)*H)) + 1 := by
  intro D r μ
  obtain ⟨hd,hu,hc⟩ := inverse_failure_budget H K h
  have hb : 0 < K * H := lt_trans Nat.zero_lt_one h
  have hK : 0 < K := Nat.pos_of_mul_pos_right hb
  have hH : 0 < H := Nat.pos_of_mul_pos_left hb
  have hbound := theorem_6_7 M H K _ q s₀ hq ht hH hK hd hu
  dsimp only at hbound
  rw [hc] at hbound
  exact hbound

end BanditRLProof.RL.TabularExploration
