import BanditRLProof.RL.TransitionCharge

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80-81.
Apply the same event to all fitted rows and all bounded nonnegative tests during a run.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory ProbabilityTheory BanditRLProof.RL.ScalarConcentration

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem uniform_charges {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
      ∀ h < H, ∀ k < K, ∀ p, ∀ q : Fin S → ℝ, (∀ z, 0 ≤ q z) → ∑ z, q z = 1 →
      ∀ f : Fin S → ℝ, (∀ z, f z ∈ Set.Icc 0 (H:ℝ)) →
        |(∑ z, stageModel x a h k p q z * f z) - ∫ z, f z ∂M.P h p| ≤
          (∫ z, f z ∂M.P h p) / H + rowCorrection H S (refinedLog S A H K δ) (stageVisits x a h k p) := by
  obtain ⟨E,hE,hb,he⟩ := lemma_6_8 H K δ M μ X hS hA hH hK hd hu hm hi hp
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hr h hh k hk p q hq ht f hf
  have hl : 0 ≤ refinedLog S A H K δ :=
    (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans
      (refined_budget S A H K δ hS hA hH hK hd hu).2.2.2
  exact lemma_6_9 (M.P h p) (stageModel x a h k p q) f _ _ _ hl hH
    (he ω hw x a hr h hh k hk p q hq ht) hf

theorem table_charges {S A H K : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S)
    (a : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin A)
    (π : ((Fin H × (Fin S × Fin A) × Fin K) → Fin S) → ℕ → ℕ → Fin S → Fin A)
    (hr : tableExecution s₀ x a π)
    (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    let μ := Measure.pi (fun i : Fin H × (Fin S × Fin A) × Fin K => M.P i.1.val i.2.1)
    ∃ E, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < H, ∀ k < K, ∀ p, ∀ q : Fin S → ℝ, (∀ z, 0 ≤ q z) → ∑ z, q z = 1 →
      ∀ f : Fin S → ℝ, (∀ z, f z ∈ Set.Icc 0 (H:ℝ)) →
        |(∑ z, stageModel (x ω) (a ω) h k p q z * f z) - ∫ z, f z ∂M.P h p| ≤
          (∫ z, f z ∂M.P h p) / H + rowCorrection H S (refinedLog S A H K δ) (stageVisits (x ω) (a ω) h k p) := by
  intro μ
  let X := fun (h : ℕ) (p : Fin S × Fin A) (i : ℕ) (ω : (Fin H × (Fin S × Fin A) × Fin K) → Fin S) =>
    if hh : h < H then (if hi : i < K then ω (⟨h,hh⟩,p,⟨i,hi⟩) else s₀) else s₀
  have hS : 0 < S := Nat.zero_lt_of_lt s₀.isLt
  have hA : 0 < A := Nat.zero_lt_of_lt (a (fun _ => s₀) 0 0).isLt
  obtain ⟨_,hm,hi,hp,hx⟩ := product_experiment M s₀ x a π hr
  obtain ⟨E,hE,hb,he⟩ := uniform_charges H K δ M μ X hS hA hH hK hd hu hm hi hp
  exact ⟨E,hE,hb,fun ω hw => he ω hw _ _ (hx ω)⟩

end BanditRLProof.RL.TabularExploration
