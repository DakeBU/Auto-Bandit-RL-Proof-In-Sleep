import BanditRLProof.RL.GapTransfer

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, p. 83.
Combine the local charge bounds and the episode decomposition to control policy regret.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def refinedCost {S A : ℕ} (H K k : ℕ) (δ : ℝ) (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A)
    (c : ℕ → Fin S × Fin A → ℝ) (j : ℕ) (p : Fin S × Fin A) : ℝ :=
  2 * tabularBonus H j (tabularLog S A H K δ) (stageVisits x a j k p) + c j p

theorem charge_total {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A)
    (H : ℕ) (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (m : ℕ → Fin S × Fin A → ℝ) (hm : ∀ j < H, ∀ p, m j p ≤ c j p + tailTransfer M v j p / H) :
    (∑ j ∈ range H, ∫ p, m j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) ≤
      (∑ j ∈ range H, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) +
      (H:ℝ)⁻¹ * ∑ j ∈ range H, ∫ z, v (j+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (j+1) := by
  rw [Finset.mul_sum,← sum_add_distrib]
  refine sum_le_sum fun j hj => ?_
  haveI := (RL.BellmanRank.occupancy_laws M (Measure.dirac s₀) π
    (fun _ => measurable_of_finite _) j).2.1
  refine (integral_mono Integrable.of_finite Integrable.of_finite (hm j (mem_range.mp hj))).trans_eq ?_
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_div,transfer_mean,div_eq_inv_mul]

theorem charge_budget {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A)
    (H : ℕ) (hH : 0 < H) (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (hc : ∀ j < H, ∀ p, 0 ≤ c j p)
    (ht : ∀ s, v H s = 0)
    (hs : ∀ j < H, ∀ s, v j s ≤ c j (s,π j s) +
      (1 + (H:ℝ)⁻¹) * tailTransfer M v j (s,π j s))
    (m : ℕ → Fin S × Fin A → ℝ) (hm : ∀ j < H, ∀ p, m j p ≤ c j p + tailTransfer M v j p / H) :
    (∑ j ∈ range H, ∫ p, m j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j) ≤
      Real.exp 1 * ∑ j ∈ range H, ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  refine (charge_total M s₀ π H v c m hm).trans ?_
  linarith only [future_average M s₀ π H hH v c hc ht hs]

theorem optimal_charge {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (s₀ : Fin S) (π : ℕ → Fin S → Fin A)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (ho : targetAccuracy H K k δ M x a) (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    (∀ j < H, ∀ s u, tabularQ (reverseData M H).r b P (H-j) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,π j s)) →
    envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
      ∑ j ∈ range H, ∫ p, modelCharge M H b P j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  intro L N P b hg
  have h := target_optimism M x a H K k δ hH hk hd hu ho q hq ht 0 (Nat.zero_le _) s₀
  exact (sub_le_sub h le_rfl).trans
    (lemma_6_5 M s₀ x a H K k δ q π (fun _ => measurable_of_finite _) hg)

theorem refined_episode {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A))
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (H K k : ℕ) (δ : ℝ)
    (hH : 0 < H) (hk : k < K) (hd : 0 < δ) (hu : δ < 1) (he : targetAccuracy H K k δ M x a)
    (q : ℕ → Fin S × Fin A → Fin S → ℝ)
    (hq : ∀ i < H, ∀ p z, 0 ≤ q i p z) (ht : ∀ i < H, ∀ p, ∑ z, q i p z = 1)
    (s₀ : Fin S) (π : ℕ → Fin S → Fin A) (c : ℕ → Fin S × Fin A → ℝ)
    (hc : ∀ j < H, ∀ p, 0 ≤ c j p) :
    let L := tabularLog S A H K δ
    let N := fun i p => stageVisits x a (H-(i+1)) k p
    let P := fun i p => stageModel x a (H-(i+1)) k p (q i p)
    let b := fun i p => tabularBonus H (H-(i+1)) L (N i p)
    (∀ j < H, ∀ s u, tabularQ (reverseData M H).r b P (H-j) (s,u) ≤
      tabularQ (reverseData M H).r b P (H-j) (s,π j s)) →
    (∀ j < H, ∀ p, ∀ f : Fin S → ℝ, (∀ y, f y ∈ Set.Icc 0 (H:ℝ)) →
      |(∑ y, stageModel x a j k p (q (H-(j+1)) p) y * f y) - ∫ y, f y ∂M.P j p| ≤
        (∫ y, f y ∂M.P j p)/H + c j p) →
    envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ≤
      Real.exp 1 * ∑ j ∈ range H, ∫ p, refinedCost H K k δ x a c j p
        ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  intro L N P b hg hf
  refine (optimal_charge M x a H K k δ s₀ π q hq ht he hH hk hd hu hg).trans ?_
  exact charge_budget M s₀ π H hH (optimismGap M H b P) (refinedCost H K k δ x a c)
    (fun j hj p => add_nonneg (mul_nonneg (by norm_num)
      (tabular_bonus_range H j L _ hj.le).1) (hc j hj p))
    (terminal_gap M H b P)
    (gap_iteration M x a H K k δ hH hk hd hu he q hq ht π c hg hf)
    (modelCharge M H b P)
    (refined_charge M x a H K k δ hH hk hd hu he q hq ht c hf)

end BanditRLProof.RL.TabularExploration
