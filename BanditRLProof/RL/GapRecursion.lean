import BanditRLProof.RL.OptimismGap

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 82-83.
Compare greedy and optimal values, iterate the inequality and obtain both bounds in Lemma 6.10.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem gap_step {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ)
    (j : ℕ) (hj : j < H) (s : Fin S) (u : Fin A)
    (hg : ∀ a, tabularQ (reverseData M H).r b P (H-j) (s,a) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,u)) :
    optimismGap M H b P j s ≤ modelCharge M H b P j (s,u) +
      ∫ y, optimismGap M H b P (j+1) y ∂M.P j (s,u) := by
  have hv : atStage M H j (s,u) ≤ envelope (atStage M H j) s :=
    le_ciSup (Set.finite_range (fun a => atStage M H j (s,a))).bddAbove u
  rw [(switch_seed M H).2.1 j hj (s,u)] at hv
  unfold optimismGap
  rw [integral_sub Integrable.of_finite Integrable.of_finite]
  linarith only [hv,charge_gap M H b P j hj s u hg]

theorem gap_iteration {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin S → Fin A) (c : ℕ → Fin S × Fin A → ℝ) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    let Δ := optimismGap M H b P
    let α := fun j p => 2 * tabularBonus H j L (stageVisits x a j k p) + c j p
    (∀ j < H, ∀ s u, tabularQ (reverseData M H).r b P (H-j) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,π j s)) →
    (∀ j < H, ∀ p, ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
      |(∑ y, stageModel x a j k p (q (H-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) →
    ∀ j < H, ∀ s, Δ j s ≤ α j (s,π j s) +
      (1 + (H:ℝ)⁻¹) * ∫ y, Δ (j+1) y ∂M.P j (s,π j s) := by
  intro L N P b Δ α hg hf j hj s
  have step := gap_step M H b P j hj s (π j s) (hg j hj s)
  have hc := refined_charge M x a H K k δ hH hk hd hu he q hq ht c hf j hj (s,π j s)
  rw [div_eq_mul_inv] at hc
  linarith only [step,hc]

theorem gap_estimate {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin S → Fin A) (c : ℕ → Fin S × Fin A → ℝ) (hc : ∀ j < H, ∀ p, 0 ≤ c j p) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    let Δ := optimismGap M H b P
    let α := fun j p => 2 * tabularBonus H j L (stageVisits x a j k p) + c j p
    (∀ j < H, ∀ s u, tabularQ (reverseData M H).r b P (H-j) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,π j s)) →
    (∀ j < H, ∀ p, ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
      |(∑ y, stageModel x a j k p (q (H-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) →
    ∀ j ≤ H, ∀ s,
      let cost := fun i => ∫ p, α (j+i) p ∂RL.BellmanRank.pairLaw
        (restartModel M j) (Measure.dirac s) (fun l => π (j+l)) i
      Δ j s ≤ ∑ i ∈ range (H-j), (1 + (H:ℝ)⁻¹)^i * cost i ∧
      (∑ i ∈ range (H-j), (1 + (H:ℝ)⁻¹)^i * cost i) ≤ Real.exp 1 * ∑ i ∈ range (H-j), cost i := by
  intro L N P b Δ α hg hf j hj s
  exact weighted_tail M π H j hH hj s Δ α (terminal_gap M H b P)
    (fun i hi p => add_nonneg (mul_nonneg (by norm_num)
      (tabular_bonus_range H i L _ hi.le).1) (hc i hi p))
    (gap_iteration M x a H K k δ hH hk hd hu he q hq ht π c hg hf)

theorem lemma_6_10 {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (ha : modelAccuracy H K δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (π : ℕ → Fin S → Fin A) (C : ℝ) (hC : 0 ≤ C) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    let Δ := optimismGap M H b P
    let c := fun j p => tabularPenalty S H C
      (Real.log (2 * (S:ℝ)^2 * A * H * K / δ)) (stageVisits x a j k p)
    let α := fun j p => 2 * tabularBonus H j L (stageVisits x a j k p) + c j p
    (∀ j < H, ∀ s u, tabularQ (reverseData M H).r b P (H-j) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,π j s)) →
    (∀ j < H, ∀ p, ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
      |(∑ y, stageModel x a j k p (q (H-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) →
    (∀ j < H, ∀ s, Δ j s ≤ α j (s,π j s) +
      (1 + (H:ℝ)⁻¹) * ∫ y, Δ (j+1) y ∂M.P j (s,π j s)) ∧
    ∀ j ≤ H, ∀ s,
      let cost := fun i => ∫ p, α (j+i) p ∂RL.BellmanRank.pairLaw
        (restartModel M j) (Measure.dirac s) (fun l => π (j+l)) i
      Δ j s ≤ ∑ i ∈ range (H-j), (1 + (H:ℝ)⁻¹)^i * cost i ∧
      (∑ i ∈ range (H-j), (1 + (H:ℝ)⁻¹)^i * cost i) ≤ Real.exp 1 * ∑ i ∈ range (H-j), cost i := by
  intro L N P b Δ c α hg hf
  have he : targetAccuracy H K k δ M x a := fun i hi p hn w => (ha i hi k hk p hn w).2
  have hl := tabular_log_range S A H K δ (Nat.zero_lt_of_lt (x 0 0).isLt)
    (Nat.zero_lt_of_lt (a 0 0).isLt) hH (Nat.zero_lt_of_lt hk) hd hu
  have hL := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (hl.1.trans hl.2)
  have hc (j : ℕ) (_ : j < H) (p : Fin S × Fin A) : 0 ≤ c j p := by
    unfold c tabularPenalty
    positivity
  exact ⟨gap_iteration M x a H K k δ hH hk hd hu he q hq ht π c hg hf,
    gap_estimate M x a H K k δ hH hk hd hu he q hq ht π c hc hg hf⟩

end BanditRLProof.RL.TabularExploration
