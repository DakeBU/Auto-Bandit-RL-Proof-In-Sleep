import BanditRLProof.RL.ValueUniformity

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-79.
Intersect the two model events and align calendar dates with the backward recursion.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def modelAccuracy {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) : Prop :=
  ∀ h < H, ∀ k < K, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin S → ℝ,
    (∑ z, |(M.P h p).real {z} - stageModel x a h k p q z|) ≤
      visitRadius S (tabularLog S A H K δ) (stageVisits x a h k p) ∧
    |(∑ z, stageModel x a h k p q z * trueContinuation M H h z) -
      ∫ z, trueContinuation M H h z ∂M.P h p| ≤
      valueRadius H (tabularLog S A H K δ) (stageVisits x a h k p)

theorem model_event {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
        modelAccuracy H K δ M x a := by
  obtain ⟨U,hU,bu,hu'⟩ := uniform_row_event H K δ M μ X hS
    (Nat.pos_of_ne_zero (NeZero.ne A)) hH hK hd hu hm hi hp
  obtain ⟨F,hF,bf,hf⟩ := lemma_6_3 H K δ M μ X hS hH hK hd hu hm hi hp
  let B := Uᶜ ∪ Fᶜ
  have hb : MeasurableSet B := hU.compl.union hF.compl
  refine ⟨Bᶜ,hb.compl,?_,?_⟩
  · have hmass : μ.real B ≤ μ.real Uᶜ + μ.real Fᶜ := measureReal_union_le _ _
    linarith only [hmass,bu,bf,probReal_add_probReal_compl (μ := μ) hU,
      probReal_add_probReal_compl (μ := μ) hF,probReal_add_probReal_compl (μ := μ) hb]
  intro ω hw x a hr h hh k hk p hn q
  have uw : ω ∈ U := by by_contra h; exact hw (Or.inl h)
  have fw : ω ∈ F := by by_contra h; exact hw (Or.inr h)
  exact ⟨hu' ω uw x a hr h hh k hk p hn q,hf ω fw x a hr h hh k hk p hn q⟩

theorem backward_estimate {S A : ℕ} (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (ha : modelAccuracy H K δ M x a)
    (k : ℕ) (hk : k < K) (q : ℕ → Fin S × Fin A → Fin S → ℝ) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    ∀ i < H, ∀ p, 0 < N i p →
      |(∑ z, P i p z * envelope (bell (reverseData M H) i) z) -
        ∫ z, envelope (bell (reverseData M H) i) z ∂(reverseData M H).P i p| ≤
        H * Real.sqrt (L / (N i p : ℝ)) := by
  intro L N P i hi p hn
  have ht := (ha (H-(i+1)) (by omega) k hk p hn (q i p)).2
  have hv : trueContinuation M H (H-(i+1)) = envelope (bell (reverseData M H) i) := by
    unfold trueContinuation atStage
    rw [show H-(H-(i+1)+1) = i by omega]
  have hr : (reverseData M H).P i = M.P (H-(i+1)) := by
    simp only [reverseData,show H-1-i = H-(i+1) by omega]
  rw [hv] at ht
  rw [hr]
  exact ht

theorem calendar_optimism {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (ha : modelAccuracy H K δ M x a)
    (k : ℕ) (hk : k < K) (hH : 0 < H) (hd : 0 < δ) (hu : δ < 1)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    ∀ h ≤ H, ∀ s, envelope (atStage M H h) s ≤ calendarValue M H b P h s := by
  exact lemma_6_4 (reverseData M H) x a H K k δ hH hk hd hu q hq ht
    (backward_estimate H K δ M x a ha k hk q)

end BanditRLProof.RL.TabularExploration
