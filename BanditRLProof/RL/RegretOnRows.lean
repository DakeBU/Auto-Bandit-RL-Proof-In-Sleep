import BanditRLProof.RL.RegretComparison

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-80.
Prove an explicit regret estimate for greedy episodes under the row and one-step sampling assumptions.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem regret_on_rows {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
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
      (4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * tabularLog S A H K δ) + δ * ((K:ℝ)*H) := by
  obtain ⟨E,hE,hb,he⟩ := simultaneous_comparison H K δ M s₀ μ X hH hK hd hu hm hi hp
  apply regret_from_comparison μ M s₀ H K x a π hr δ hH hK hd hu E hE hb
  intro ω hw k hk
  exact he ω hw (x ω) (a ω) (hx ω) k hk (π ω k) (hg ω k hk)

theorem reward_shortfall_on_rows {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows H K (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < K, greedyEpisode H K δ M (x ω) (a ω) k (π ω k)) :
    (∫ ω, K * envelope (atStage M H 0) s₀ -
      (∑ k ∈ range K, ∑ h ∈ range H, M.r h (x ω k h,a ω k h)) ∂μ) ≤
      min ((K:ℝ)*H) ((4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * tabularLog S A H K δ) + δ * ((K:ℝ)*H)) := by
  rw [← regret_reward_identity μ M s₀ H K x a π hr]
  exact le_min (expected_regret_range μ M s₀ H K π).2
    (regret_on_rows μ M s₀ H K x a π hr δ hH hK hd hu X hm hi hp hx hg)

theorem inverse_failure_budget (H K : ℕ) (h : 1 < K * H) :
    0 < (1 / ((K:ℝ)*H)) ∧ (1 / ((K:ℝ)*H)) < 1 ∧ (1 / ((K:ℝ)*H)) * ((K:ℝ)*H) = 1 := by
  have hb : 1 < (K:ℝ)*H := by exact_mod_cast h
  have hp : 0 < (K:ℝ)*H := lt_trans zero_lt_one hb
  exact ⟨one_div_pos.mpr hp, (div_lt_one hp).mpr hb, one_div_mul_cancel hp.ne'⟩

theorem tuned_regret_on_rows {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (h : 1 < K * H)
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p)
    (hx : ∀ ω, readsRows H K (fun j u i => X j u i ω) (x ω) (a ω))
    (hg : ∀ ω, ∀ k < K, greedyEpisode H K (1 / ((K:ℝ)*H)) M (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ H K π ≤
      (4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * tabularLog S A H K (1 / ((K:ℝ)*H))) + 1 := by
  obtain ⟨hd,hu,hc⟩ := inverse_failure_budget H K h
  have hb : 0 < K * H := lt_trans Nat.zero_lt_one h
  have hK : 0 < K := Nat.pos_of_mul_pos_right hb
  have hH : 0 < H := Nat.pos_of_mul_pos_left hb
  have ht := regret_on_rows μ M s₀ H K x a π hr _ hH hK hd hu X hm hi hp hx hg
  rw [hc] at ht
  exact ht

end BanditRLProof.RL.TabularExploration
