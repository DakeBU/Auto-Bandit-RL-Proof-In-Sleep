import BanditRLProof.RL.GreedyEpisode

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-80.
Use a common event for every compatible history and simplify the expected sum of visit prices.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem simultaneous_comparison {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
        ∀ k < K, ∀ π, greedyEpisode H K δ M x a k π →
        envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
          visitCoefficient S H (tabularLog S A H K δ) * episodePrice H M s₀ x a k π := by
  obtain ⟨E,hE,hb,ha⟩ := model_event H K δ M μ X (Fin.pos s₀) hH hK hd hu hm hi hp
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hx k hk π hg
  exact greedy_episode_regret H K δ M s₀ x a k π (ha ω hw x a hx) hk hH hK hd hu hg

theorem price_rate_identity (S A H K : ℕ) (L : ℝ) (hl : 0 ≤ L) :
    visitCoefficient S H L * (2 * H * Real.sqrt ((S:ℝ)*A*K)) =
      (4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * L) := by
  unfold visitCoefficient
  have hs : 0 ≤ (S:ℝ) := by positivity
  have step : Real.sqrt (S * L) * Real.sqrt ((S:ℝ)*A*K) =
      S * Real.sqrt (A * (K:ℝ) * L) := by
    rw [← Real.sqrt_mul (by positivity)]
    rw [show S * L * ((S:ℝ)*A*K) = ((S:ℝ)*S) * (A * (K:ℝ) * L) by ring,
        Real.sqrt_mul (by positivity),Real.sqrt_mul_self hs]
  calc
    _ = ((2 + 2 * Real.sqrt 2) * H * (2 * (H:ℝ))) *
        (Real.sqrt (S * L) * Real.sqrt ((S:ℝ)*A*K)) := by ring
    _ = _ := by rw [step]; ring

theorem regret_from_comparison {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (E : Set Ω) (hE : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (he : ∀ ω ∈ E, ∀ k < K,
      envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H (π ω k)
        (fun _ => measurable_of_finite _) 0 s₀ ≤
      visitCoefficient S H (tabularLog S A H K δ) * episodePrice H M s₀ (x ω) (a ω) k (π ω k)) :
    expectedRegret μ M s₀ H K π ≤
      (4 + 4 * Real.sqrt 2) * (H:ℝ)^2 * S * Real.sqrt (A * (K:ℝ) * tabularLog S A H K δ) + δ * ((K:ℝ)*H) := by
  have hl : 0 ≤ tabularLog S A H K δ :=
    le_trans (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
      (tabular_log_range S A H K δ (Fin.pos s₀) (NeZero.pos A) hH hK hd hu).1
  have hc : 0 ≤ visitCoefficient S H (tabularLog S A H K δ) := by
    unfold visitCoefficient
    positivity
  have h := regret_by_visit_cost μ M s₀ H K x a π hr _ δ hc E hE hb he
  rw [price_rate_identity S A H K _ hl] at h
  exact h

end BanditRLProof.RL.TabularExploration
