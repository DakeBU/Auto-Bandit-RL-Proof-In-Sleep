import BanditRLProof.RL.TabularModelError

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 78.
Decompose the starting gap for a policy greedy in the raw table under its true state and action laws.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem raw_policy_gap {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (s₀ : Fin S)
    (π : ℕ → Fin S → Fin A) (hp : ∀ i, Measurable (π i))
    (hπ : ∀ h < H, ∀ s u, tabularQ (reverseData M H).r b P (H-h) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-h) (s,π h s)) :
    calendarValue M H b P 0 s₀ - RL.BellmanRank.returnAt M H π hp 0 s₀ ≤
      ∑ h ∈ range H, ∫ p, modelCharge M H b P h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  apply episode_unroll M s₀ π H
    (fun h s => calendarValue M H b P h s - RL.BellmanRank.returnAt M H π hp h s)
    (modelCharge M H b P)
  · intro s
    rw [calendar_end, (RL.BellmanRank.dated_return M H π hp).2.1, sub_zero]
  · exact fun h hh s => calendar_step M H b P π hp h hh s (hπ h hh s)

theorem chosen_policy_gap {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (s₀ : Fin S) :
    let π := calendarAction M H b P
    let hp : ∀ h, Measurable (π h) := fun _ => measurable_of_finite _
    calendarValue M H b P 0 s₀ - RL.BellmanRank.returnAt M H π hp 0 s₀ ≤
      ∑ h ∈ range H, ∫ p, modelCharge M H b P h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  intro π hp
  exact raw_policy_gap M H b P s₀ π hp (fun h _ s => calendar_max M H b P h s)

theorem lemma_6_5 {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ) (π : ℕ → Fin S → Fin A) (hp : ∀ i, Measurable (π i)) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    (∀ h < H, ∀ s u, tabularQ (reverseData M H).r b P (H-h) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-h) (s,π h s)) →
    calendarValue M H b P 0 s₀ - RL.BellmanRank.returnAt M H π hp 0 s₀ ≤
      ∑ h ∈ range H, ∫ p, modelCharge M H b P h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  intro L N b P hπ
  exact raw_policy_gap M H b P s₀ π hp hπ

end BanditRLProof.RL.TabularExploration
