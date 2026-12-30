import BanditRLProof.RL.VisitUniformity

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-77.
Transfer the common event to actual visits and to functions chosen after observing the data.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem observed_row_bound {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (R : ℕ → Fin S × Fin A → ℕ → Fin S) (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (hr : readsRows H K R x a) (h k : ℕ) (hh : h < H) (hk : k < K) (p : Fin S × Fin A)
    (hn : 0 < stageVisits x a h k p) (q : Fin S → ℝ)
    (he : ∀ h < H, ∀ n, 0 < n → n ≤ K →
        ∀ p, (∑ z, |(M.P h p).real {z} - streamWeight (R h p) n z|) ≤
          visitRadius S (tabularLog S A H K δ) n) :
    (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius S (tabularLog S A H K δ) (stageVisits x a h k p) := by
  simp_rw [prefix_rows H K R x a hr h k hh hk p hn q]
  exact he h hh _ hn ((stage_visits_le x a h k p).trans hk.le) p

theorem uniform_row_event {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
      ∀ h < H, ∀ k < K, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin S → ℝ,
        (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius S (tabularLog S A H K δ) (stageVisits x a h k p) := by
  obtain ⟨E,hE,hb,he⟩ := prefix_event H K δ M μ X hS hA hH hK hd hu hm hi hp
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hr h hh k hk p hn q
  exact observed_row_bound H K δ M _ x a hr h k hh hk p hn q (he ω hw)

theorem lemma_6_2 {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
      ∀ h < H, ∀ k < K, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin S → ℝ,
        (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤ visitRadius S (tabularLog S A H K δ) (stageVisits x a h k p) ∧
        ∀ v : Fin S → ℝ, (∀ z, v z ∈ Set.Icc 0 (H:ℝ)) →
          |(∑ z, stageModel x a h k p q z * v z) - ∫ z, v z ∂M.P h p| ≤
            (H:ℝ) * visitRadius S (tabularLog S A H K δ) (stageVisits x a h k p) := by
  obtain ⟨E,hE,hb,he⟩ := uniform_row_event H K δ M μ X hS hA hH hK hd hu hm hi hp
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hr h hh k hk p hn q
  have ha := he ω hw x a hr h hh k hk p hn q
  refine ⟨ha,?_⟩
  intro v hv
  exact row_integral_error (M.P h p) _ v H _ (by positivity)
    (fun z => by rw [abs_of_nonneg (hv z).1]; exact (hv z).2) ha

end BanditRLProof.RL.TabularExploration
