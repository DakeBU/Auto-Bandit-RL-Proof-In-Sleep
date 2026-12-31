import BanditRLProof.RL.ExplorationPrice

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75-80.
Integrate the row bound under the chosen policy and use optimism to control a single episode.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def greedyEpisode {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) (π : ℕ → Fin S → Fin A) : Prop :=
  ∃ q : ℕ → Fin S × Fin A → Fin S → ℝ,
    (∀ i < H, ∀ p z, 0 ≤ q i p z) ∧ (∀ i < H, ∀ p, ∑ z, q i p z = 1) ∧
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    ∀ h < H, ∀ s u, tabularQ (reverseData M H).r b P (H-h) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-h) (s,π h s)

def episodePrice {S A : ℕ} (H : ℕ) (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) (π : ℕ → Fin S → Fin A) : ℝ :=
  ∑ h ∈ range H, ∫ p, 1 / Real.sqrt ((stageVisits x a h k p : ℝ) + 1)
    ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h

theorem selected_episode {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    greedyEpisode H K δ M x a k (calendarAction M H b P) := by
  intro L N P b
  refine ⟨q,hq,ht,?_⟩
  intro _ _ _ _ h _ s
  exact calendar_max M H b P h s

theorem charge_average_le {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (π : ℕ → Fin S → Fin A) (h : ℕ) (c : Fin S × Fin A → ℝ) (C : ℝ)
    (N : Fin S × Fin A → ℕ) (hc : ∀ p, c p ≤ C * (1 / Real.sqrt ((N p:ℝ)+1))) :
    (∫ p, c p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h) ≤
      C * (∫ p, 1 / Real.sqrt ((N p:ℝ)+1) ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h) := by
  haveI := (RL.BellmanRank.occupancy_laws M (Measure.dirac s₀)
    π (fun _ => measurable_of_finite _) h).2.1
  rw [← integral_const_mul]
  exact integral_mono Integrable.of_finite Integrable.of_finite hc

theorem episode_charge_le {S A : ℕ} (H : ℕ) (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) (π : ℕ → Fin S → Fin A)
    (c : ℕ → Fin S × Fin A → ℝ) (C : ℝ)
    (hc : ∀ h < H, ∀ p, c h p ≤ C * (1 / Real.sqrt ((stageVisits x a h k p:ℝ)+1))) :
    (∑ h ∈ range H, ∫ p, c h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h)
      ≤ C * episodePrice H M s₀ x a k π := by
  unfold episodePrice
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun h hh =>
    charge_average_le M s₀ π h (c h) C (stageVisits x a h k) (hc h (mem_range.mp hh))

theorem greedy_episode_regret {S A : ℕ} [NeZero A] (H K : ℕ) (δ : ℝ) (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (k : ℕ) (π : ℕ → Fin S → Fin A)
    (ha : modelAccuracy H K δ M x a) (hk : k < K) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (hg : greedyEpisode H K δ M x a k π) :
    envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
      visitCoefficient S H (tabularLog S A H K δ) * episodePrice H M s₀ x a k π := by
  obtain ⟨q,hq,ht,hπ⟩ := hg
  have ho := calendar_optimism H K δ M x a ha k hk hH hd hu q hq ht 0 (Nat.zero_le _) s₀
  have he := lemma_6_5 M s₀ x a H K k δ q π (fun _ => measurable_of_finite _) hπ
  refine le_trans (sub_le_sub ho (le_refl _)) (le_trans he ?_)
  exact episode_charge_le H M s₀ x a k π _ _
    (planned_charge_bound H K δ M x a ha k hk (Fin.pos s₀) hH hK hd hu q hq ht)

end BanditRLProof.RL.TabularExploration
