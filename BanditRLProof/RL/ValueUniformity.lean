import BanditRLProof.RL.ValueDeviation

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 77-79.
Fix the true continuation before taking the union over rows, dates and sample counts.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def trueContinuation {S A : ℕ} (M : Model (Fin S) (Fin A)) (H h : ℕ) : Fin S → ℝ :=
  envelope (atStage M H (h+1))

theorem continuation_range {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H h : ℕ) (z : Fin S) :
    trueContinuation M H h z ∈ Set.Icc 0 (H:ℝ) := by
  have hz := (envelope_bounds (bell_bounds (reverseData M H)
    (countable_actions _ H) (H-(h+1)) (Nat.sub_le _ _)) z).1
  exact ⟨hz.1, hz.2.trans (Nat.cast_le.mpr (Nat.sub_le _ _))⟩

theorem uniform_fixed_prefixes {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p)
    (f : ℕ → Fin S → ℝ) (hf : ∀ h < H, ∀ z, f h z ∈ Set.Icc 0 (H:ℝ)) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ h < H, ∀ p, ∀ n, 0 < n → n ≤ K →
        |(∑ z, streamWeight (fun i => X h p i ω) n z * f h z) - ∫ z, f h z ∂M.P h p| ≤
          valueRadius H (tabularLog S A H K δ) n := by
  let I := Fin H × (Fin S × Fin A) × Fin K
  let P := fun (i : I) (ω : Ω) =>
    |(∑ z, streamWeight (fun j => X i.1.val i.2.1 j ω) (i.2.2.val+1) z * f i.1.val z) -
      ∫ z, f i.1.val z ∂M.P i.1.val i.2.1| ≤
      valueRadius H (tabularLog S A H K δ) (i.2.2.val+1)
  have hA := Nat.pos_of_ne_zero (NeZero.ne A)
  have each (i : I) : ∃ E : Set Ω, MeasurableSet E ∧
      1 - (δ/2) / ((S:ℝ)*A*H*K) ≤ μ.real E ∧ ∀ ω ∈ E, P i ω := by
    have hl : i.2.2.val + 1 ≤ K := i.2.2.isLt
    exact fixed_value_event (i.2.2.val+1) (Nat.succ_pos _) μ (M.P i.1 i.2.1) (X i.1 i.2.1)
      (fun j hj => hm _ i.1.isLt _ j (hj.trans_le hl))
      (hi _ i.1.isLt _ _ (Nat.succ_pos _) hl)
      (fun j hj => hp _ i.1.isLt _ j (hj.trans_le hl))
      (f i.1) H hH (hf _ i.1.isLt) δ hS hA hK hd hu
  obtain ⟨E,hE,hb,he⟩ := simultaneous_events μ _ P each
  have hc : (Fintype.card I:ℝ) * ((δ/2)/((S:ℝ)*A*H*K)) = δ/2 := by
    simp only [I,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul]
    field_simp
  rw [hc] at hb
  refine ⟨E,hE,hb,?_⟩
  intro ω hw h hh p n hn hnk
  cases n with
  | zero => omega
  | succ n => exact he ω hw (⟨h,hh⟩,p,⟨n,hnk⟩)

theorem lemma_6_3 {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (X : ℕ → Fin S × Fin A → ℕ → Ω → Fin S)
    (hS : 0 < S) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hm : ∀ h < H, ∀ p i, i < K → Measurable (X h p i))
    (hi : ∀ h < H, ∀ p n, 0 < n → n ≤ K → ProbabilityTheory.iIndepFun (fun i : Fin n => X h p i.val) μ)
    (hp : ∀ h < H, ∀ p i, i < K → μ.map (X h p i) = M.P h p) :
    ∃ E : Set Ω, MeasurableSet E ∧ 1 - δ/2 ≤ μ.real E ∧
      ∀ ω ∈ E, ∀ x a, readsRows H K (fun j u i => X j u i ω) x a →
      ∀ h < H, ∀ k < K, ∀ p, 0 < stageVisits x a h k p → ∀ q : Fin S → ℝ,
        |(∑ z, stageModel x a h k p q z * trueContinuation M H h z) -
          ∫ z, trueContinuation M H h z ∂M.P h p| ≤
          valueRadius H (tabularLog S A H K δ) (stageVisits x a h k p) := by
  obtain ⟨E,hE,hb,he⟩ := uniform_fixed_prefixes H K δ M μ X hS hH hK hd hu hm hi hp
    (trueContinuation M H) (fun h _ => continuation_range M H h)
  refine ⟨E,hE,hb,?_⟩
  intro ω hw x a hr h hh k hk p hn q
  simp_rw [prefix_rows H K (fun j u i => X j u i ω) x a hr h k hh hk p hn q]
  exact he ω hw h hh p _ hn ((stage_visits_le x a h k p).trans hk.le)

end BanditRLProof.RL.TabularExploration
