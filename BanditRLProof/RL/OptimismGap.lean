import BanditRLProof.RL.RestartedRollout

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 82-83.
Protect the true continuation, bound the optimistic gap and control the resulting model charge.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def targetAccuracy {S A : ℕ} (H K k : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) : Prop :=
  ∀ j < H, ∀ p, 0 < stageVisits x a j k p → ∀ w : Fin S → ℝ,
    |(∑ y, stageModel x a j k p w y * trueContinuation M H j y) -
      ∫ y, trueContinuation M H j y ∂M.P j p| ≤
    valueRadius H (tabularLog S A H K δ) (stageVisits x a j k p)

theorem target_optimism {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    ∀ j ≤ H, ∀ s, envelope (atStage M H j) s ≤ calendarValue M H b P j s := by
  intro L N P b
  apply lemma_6_4 (reverseData M H) x a H K k δ hH hk hd hu q hq ht
  intro i hi p hn
  have te := he (H-(i+1)) (by omega) p hn (q i p)
  have hv : trueContinuation M H (H-(i+1)) = envelope (bell (reverseData M H) i) := by
    unfold trueContinuation atStage
    rw [show H-(H-(i+1)+1) = i by omega]
  have hr : (reverseData M H).P i = M.P (H-(i+1)) := by
    simp only [reverseData,show H-1-i = H-(i+1) by omega]
  rw [hv] at te
  rw [hr]
  exact te

theorem true_value_bonus {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (j : ℕ) (hj : j < H) (p : Fin S × Fin A)
    (w : Fin S → ℝ) (hw : ∀ y, 0 ≤ w y) (ht : ∑ y, w y = 1) :
    |(∑ y, stageModel x a j k p w y * trueContinuation M H j y) -
      ∫ y, trueContinuation M H j y ∂M.P j p| ≤
    tabularBonus H j (tabularLog S A H K δ) (stageVisits x a j k p) := by
  have hl := (tabular_log_range S A H K δ (Nat.zero_lt_of_lt p.1.isLt)
    (Nat.zero_lt_of_lt p.2.isLt) hH (Nat.zero_lt_of_lt hk) hd hu).1
  rcases capped_radius H j (stageVisits x a j k p) _ hj.le hl with hb | ⟨hn,hb⟩
  · have hs := stage_stochastic x a j k p w hw ht
    have hv (z : Fin S) : trueContinuation M H j z ∈ Set.Icc 0 ((H-j:ℕ):ℝ) := by
      have hz := (envelope_bounds (bell_bounds (reverseData M H)
        (countable_actions _ H) (H-(j+1)) (Nat.sub_le _ _)) z).1
      exact ⟨hz.1, hz.2.trans (Nat.cast_le.mpr (by omega))⟩
    refine (probability_span (M.P j p) _ _ (H-j) hs.1 hs.2 hv).trans ?_
    rw [Nat.cast_sub hj.le]
    exact hb
  · exact (he j hj p hn w).trans hb

theorem gap_box {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    ∀ j ≤ H, ∀ s, optimismGap M H b P j s ∈ Set.Icc 0 (H:ℝ) := by
  intro L N P b j hj s
  have hv := (envelope_bounds (bell_bounds (reverseData M H)
    (countable_actions _ H) (H-j) (Nat.sub_le _ _)) s).1
  exact ⟨sub_nonneg.mpr (target_optimism M x a H K k δ hH hk hd hu he q hq ht j hj s),
    (sub_le_self _ hv.1).trans (planned_range H K δ M x a k q hq ht j s).2⟩

theorem refined_charge {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (c : ℕ → Fin S × Fin A → ℝ) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    let Δ := optimismGap M H b P
    let α := fun j p => 2 * tabularBonus H j L (stageVisits x a j k p) + c j p
    (∀ j < H, ∀ p, ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
      |(∑ y, stageModel x a j k p (q (H-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) →
    ∀ j < H, ∀ p, modelCharge M H b P j p ≤ α j p + (∫ y, Δ (j+1) y ∂M.P j p)/H := by
  intro L N P b Δ α hf j hj p
  let i := H-(j+1)
  have hi : i < H := by unfold i; omega
  have hdate : H-(i+1) = j := by unfold i; omega
  let W := stageModel x a j k p (q i p)
  have hΔ := (abs_le.mp (hf j hj p (Δ (j+1))
    (gap_box M x a H K k δ hH hk hd hu he q hq ht (j+1) hj))).2
  have hV := (abs_le.mp (true_value_bonus M x a H K k δ hH hk hd hu he
    j hj p (q i p) (hq i hi p) (ht i hi p))).2
  have hdif : (∑ z, W z * Δ (j+1) z) =
      (∑ z, W z * calendarValue M H b P (j+1) z) -
      ∑ z, W z * trueContinuation M H j z := by
    simp only [Δ,optimismGap,trueContinuation,mul_sub,sum_sub_distrib]
  have hint : (∫ z, Δ (j+1) z ∂M.P j p) =
      (∫ z, calendarValue M H b P (j+1) z ∂M.P j p) -
      ∫ z, trueContinuation M H j z ∂M.P j p :=
    integral_sub Integrable.of_finite Integrable.of_finite
  have hb : b i p = tabularBonus H j L (stageVisits x a j k p) := by
    simp only [b,N,hdate]
  have hp : P i p = W := by simp only [W,P,hdate]
  unfold modelCharge
  rw [hb,hp]
  dsimp only [α]
  linarith only [hdif,hint,hΔ,hV]

end BanditRLProof.RL.TabularExploration
