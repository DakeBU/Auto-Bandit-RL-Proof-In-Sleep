import BanditRLProof.RL.RefinedCounting

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 80, 84.
Average the costs along the actual run and pay for the complement of the common event.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def occupiedCosts {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ) (δ : ℝ)
    (x : ℕ → ℕ → Fin S) (a : ℕ → ℕ → Fin A) (π : ℕ → ℕ → Fin S → Fin A) : ℝ :=
  ∑ k ∈ range K, ∑ h ∈ range H, ∫ p, refinedPrice H K δ x a k h p
    ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π k) h

theorem refined_occupancy {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) (δ : ℝ)
    (k h : ℕ) (hk : k < K) (hh : h < H) :
    (∫ ω, ∫ p, refinedPrice H K δ (x ω) (a ω) k h p
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h ∂μ) =
      ∫ ω, refinedPrice H K δ (x ω) (a ω) k h (x ω k h,a ω k h) ∂μ := by
  symm
  apply pair_occupancy μ M s₀ H K x a π hr k h hk hh
    (fun ω p => refinedPrice H K δ (x ω) (a ω) k h p)
  intro ω ω' hp he
  funext p
  have hcount := congrFun (visits_known H k h x a π hh ω ω' hp he) p
  dsimp only [refinedPrice,refinedCost] at hcount ⊢
  rw [hcount]

theorem mean_refined_charge {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) (δ : ℝ)
    (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1) :
    (∫ ω, occupiedCosts M s₀ H K δ (x ω) (a ω) (π ω) ∂μ) ≤
      16 * refinedScale S A H K δ := by
  have he : (∫ ω, occupiedCosts M s₀ H K δ (x ω) (a ω) (π ω) ∂μ) =
      ∫ ω, ∑ k ∈ range K, ∑ h ∈ range H,
        refinedPrice H K δ (x ω) (a ω) k h (x ω k h,a ω k h) ∂μ := by
    unfold occupiedCosts
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
        integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    refine sum_congr rfl fun k hk => ?_
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
        integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    exact sum_congr rfl fun h hh =>
      refined_occupancy μ M s₀ H K x a π hr δ k h (mem_range.mp hk) (mem_range.mp hh)
  rw [he]
  refine (integral_mono Integrable.of_finite (integrable_const _)
    (fun ω => refined_path_cost H K δ (x ω) (a ω) hH hK hd hu)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

theorem charged_expectation {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (G B : Ω → ℝ) (T δ : ℝ) (ht : 0 ≤ T)
    (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hg : ∀ ω, G ω ≤ T) (hn : ∀ ω, 0 ≤ B ω) (hs : ∀ ω ∈ E, G ω ≤ B ω) :
    (∫ ω, G ω ∂μ) ≤ (∫ ω, B ω ∂μ) + δ * T := by
  have hz (ω : Ω) : G ω ≤ B ω + Eᶜ.indicator (fun _ => T) ω := by
    by_cases hw : ω ∈ E
    · rw [Set.indicator_of_notMem (show ω ∉ Eᶜ from fun h => h hw),add_zero]
      exact hs ω hw
    · rw [Set.indicator_of_mem (show ω ∈ Eᶜ from hw)]
      exact le_add_of_nonneg_of_le (hn ω) (hg ω)
  have hmean : (∫ ω, G ω ∂μ) ≤ ∫ ω, B ω + Eᶜ.indicator (fun _ => T) ω ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite hz
  rw [integral_add Integrable.of_finite Integrable.of_finite,
    integral_indicator he.compl,setIntegral_const,smul_eq_mul] at hmean
  have hbad : μ.real Eᶜ ≤ δ := by
    linarith only [probReal_add_probReal_compl (μ := μ) he,hb]
  exact hmean.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hbad ht))

theorem refined_comparison {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) (δ : ℝ) (hH : 0 < H) (hK : 0 < K) (hd : 0 < δ) (hu : δ < 1)
    (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hc : ∀ ω ∈ E, ∀ k < K,
      envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ≤
        Real.exp 1 * ∑ h ∈ range H, ∫ p, refinedPrice H K δ (x ω) (a ω) k h p
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) :
    expectedRegret μ M s₀ H K π ≤ (16 * Real.exp 1) * refinedScale S A H K δ + δ * ((K:ℝ)*H) := by
  let G := fun ω => ∑ k ∈ range K,
    (envelope (atStage M H 0) s₀ -
      RL.BellmanRank.returnAt M H (π ω k) (fun _ => measurable_of_finite _) 0 s₀)
  let B := fun ω => Real.exp 1 * occupiedCosts M s₀ H K δ (x ω) (a ω) (π ω)
  have hg (ω : Ω) : G ω ≤ (K:ℝ)*H := by
    refine (sum_le_sum fun k _ => (episode_gap_range M s₀ H (π ω k)).2).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  have hn (ω : Ω) : 0 ≤ B ω := by
    refine mul_nonneg (Real.exp_pos 1).le ?_
    exact sum_nonneg fun k _ => sum_nonneg fun j hj => integral_nonneg fun p =>
      refined_price_nonneg H K δ (x ω) (a ω) hH hK hd hu k j (mem_range.mp hj) p
  have hs (ω : Ω) (hw : ω ∈ E) : G ω ≤ B ω := by
    unfold B occupiedCosts
    rw [mul_sum]
    exact sum_le_sum fun k hk => hc ω hw k (mem_range.mp hk)
  refine (charged_expectation μ G B _ δ (by positivity) E he hb hg hn hs).trans ?_
  apply add_le_add _ le_rfl
  unfold B
  rw [integral_const_mul]
  exact (mul_le_mul_of_nonneg_left
    (mean_refined_charge μ M s₀ H K x a π hr δ hH hK hd hu)
    (Real.exp_pos 1).le).trans_eq (by ring)

end BanditRLProof.RL.TabularExploration
