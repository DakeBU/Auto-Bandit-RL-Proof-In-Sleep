import BanditRLProof.RL.EpisodeCharges

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, p. 83.
Obtain the single episode inequality in Lemma 6.11 and make it usable with a uniform function bound.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem greedy_episode_cost {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (s₀ : Fin S) (π : ℕ → Fin S → Fin A) (c : ℕ → Fin S × Fin A → ℝ)
    (hc : ∀ j < H, ∀ p, 0 ≤ c j p) (hg : greedyEpisode H K δ M x a k π)
    (hf : ∀ j < H, ∀ p, ∀ w : Fin S → ℝ, (∀ y, 0 ≤ w y) → ∑ y, w y = 1 →
      ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
        |(∑ y, stageModel x a j k p w y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) :
    envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range H, ∫ p, refinedCost H K k δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  obtain ⟨q,hq,ht,hπ⟩ := hg
  refine refined_episode M x a H K k δ hH hk hd hu he q hq ht s₀ π c hc hπ ?_
  intro j hj p
  have hi : H-(j+1) < H := by omega
  exact hf j hj p (q (H-(j+1)) p) (hq _ hi p) (ht _ hi p)

theorem penalty_nonnegative (S A H K : ℕ) (δ C : ℝ)
    (hS : 0 < S) (hA : 0 < A) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hC : 0 ≤ C) (n : ℕ) :
    0 ≤ tabularPenalty S H C (Real.log (2 * (S:ℝ)^2 * A * H * K / δ)) n := by
  have hl := tabular_log_range S A H K δ hS hA hH hK hd hu
  have hL := (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans (hl.1.trans hl.2)
  unfold tabularPenalty
  positivity

theorem lemma_6_11 {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (ha : modelAccuracy H K δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (s₀ : Fin S) (π : ℕ → Fin S → Fin A) (C : ℝ) (hC : 0 ≤ C) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    let c := fun j p => tabularPenalty S H C
      (Real.log (2 * (S:ℝ)^2 * A * H * K / δ)) (stageVisits x a j k p)
    (∀ j < H, ∀ s u, tabularQ (reverseData M H).r b P (H-j) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,π j s)) →
    (∀ j < H, ∀ p, ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
      |(∑ y, stageModel x a j k p (q (H-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) →
    envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range H, ∫ p, refinedCost H K k δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  intro L N P b c hg hf
  have he : targetAccuracy H K k δ M x a := fun i hi p hn w => (ha i hi k hk p hn w).2
  have hc (j : ℕ) (_ : j < H) (p : Fin S × Fin A) : 0 ≤ c j p :=
    penalty_nonnegative S A H K δ C (Fin.pos s₀) (Fin.pos p.2) hH
      (Nat.zero_lt_of_lt hk) hd hu hC _
  exact refined_episode M x a H K k δ hH hk hd hu he q hq ht s₀ π c hc hg hf

end BanditRLProof.RL.TabularExploration
