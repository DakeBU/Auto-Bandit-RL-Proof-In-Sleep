import BanditRLProof.RL.EpisodeReturn

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-75, 78-80.
Express expected regret through observed rewards and convert a per-episode comparison into a cumulative bound.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def expectedRegret {S A : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ) (π : Ω → ℕ → ℕ → Fin S → Fin A) : ℝ :=
  ∫ ω, ∑ k ∈ range K, (envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H (π ω k) (fun _ => measurable_of_finite _) 0 s₀) ∂μ

theorem episode_gap_range {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (H : ℕ) (π : ℕ → Fin S → Fin A) :
    envelope (atStage M H 0) s₀ -
      RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ ∈ Set.Icc 0 (H:ℝ) := by
  let P := reverseData M H
  let hp : ∀ i, Measurable (π i) := fun _ => measurable_of_finite _
  let r := dated H π hp
  let u : Past (Fin S) (Fin A) := fun _ => Sum.inl ()
  have hu := (policy_upper P r (countable_actions P H) (H-0) (Nat.sub_le _ _)).2 u s₀
  have hv := ((policy_bounds P r (H-0)).2.2 u s₀).1
  have ht := (envelope_bounds (bell_bounds P (countable_actions P H) (H-0)
    (Nat.sub_le _ _)) s₀).1.2
  refine ⟨sub_nonneg.mpr hu,?_⟩
  exact (sub_le_self _ hv).trans (ht.trans (Nat.cast_le.mpr (Nat.sub_le _ _)))

theorem regret_reward_identity {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) :
    expectedRegret μ M s₀ H K π =
      ∫ ω, K * envelope (atStage M H 0) s₀ -
        (∑ k ∈ range K, ∑ h ∈ range H, M.r h (x ω k h,a ω k h)) ∂μ := by
  let z := envelope (atStage M H 0) s₀
  have hs (ω : Ω) : (K:ℝ) * z - (∑ k ∈ range K, ∑ h ∈ range H, M.r h (x ω k h,a ω k h)) =
      ∑ k ∈ range K, (z - ∑ h ∈ range H, M.r h (x ω k h,a ω k h)) := by
    rw [sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  unfold expectedRegret
  unfold z at hs
  simp_rw [hs]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
      integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  refine sum_congr rfl fun k hk => ?_
  rw [integral_sub Integrable.of_finite Integrable.of_finite,
      integral_sub Integrable.of_finite Integrable.of_finite]
  have he := expected_episode_reward μ M s₀ H K x a π hr k (mem_range.mp hk)
    (fun _ => 1) (by intro _ _ _ _; rfl)
  simp only [one_mul] at he
  rw [he]

theorem expected_regret_range {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (π : Ω → ℕ → ℕ → Fin S → Fin A) :
    expectedRegret μ M s₀ H K π ∈ Set.Icc 0 ((K:ℝ)*H) := by
  constructor
  · exact integral_nonneg fun ω => sum_nonneg fun k _ => (episode_gap_range M s₀ H (π ω k)).1
  unfold expectedRegret
  refine (integral_mono Integrable.of_finite (integrable_const ((K:ℝ)*H)) ?_).trans_eq ?_
  · intro ω
    refine (sum_le_sum fun k _ => (episode_gap_range M s₀ H (π ω k)).2).trans_eq ?_
    rw [sum_const,card_range,nsmul_eq_mul]
  · rw [integral_const,probReal_univ,one_smul]

theorem regret_by_visit_cost {S A : ℕ} [NeZero A] {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (C δ : ℝ) (hc : 0 ≤ C) (E : Set Ω) (he : MeasurableSet E) (hb : 1 - δ ≤ μ.real E)
    (hcst : ∀ ω ∈ E, ∀ k < K,
      envelope (atStage M H 0) s₀ - RL.BellmanRank.returnAt M H (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ≤
        C * (∑ h ∈ range H, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h)) :
    expectedRegret μ M s₀ H K π ≤ C * (2 * H * Real.sqrt ((S:ℝ)*A*K)) + δ * ((K:ℝ)*H) := by
  let B := fun ω => ∑ k ∈ range K, ∑ h ∈ range H, ∫ p,
    1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p:ℝ)+1)
    ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h
  let G := fun ω => ∑ k ∈ range K,
    (envelope (atStage M H 0) s₀ -
      RL.BellmanRank.returnAt M H (π ω k) (fun _ => measurable_of_finite _) 0 s₀)
  let T := (K:ℝ) * H
  have hn (ω : Ω) : 0 ≤ B ω := by
    apply sum_nonneg
    intro k _
    apply sum_nonneg
    intro h _
    exact integral_nonneg fun p => by positivity
  have hpath (ω : Ω) : G ω ≤ C * B ω + Eᶜ.indicator (fun _ => T) ω := by
    by_cases hm : ω ∈ E
    · rw [Set.indicator_of_notMem (show ω ∉ Eᶜ from fun h => h hm),add_zero]
      unfold B
      rw [mul_sum]
      exact sum_le_sum fun k hk => hcst ω hm k (mem_range.mp hk)
    · rw [Set.indicator_of_mem (show ω ∈ Eᶜ from hm)]
      refine le_add_of_nonneg_of_le (mul_nonneg hc (hn ω)) ?_
      refine (sum_le_sum fun k _ => (episode_gap_range M s₀ H (π ω k)).2).trans_eq ?_
      rw [sum_const,card_range,nsmul_eq_mul]
  have hmean : (∫ ω, G ω ∂μ) ≤ ∫ ω, C * B ω + Eᶜ.indicator (fun _ => T) ω ∂μ :=
    integral_mono Integrable.of_finite Integrable.of_finite hpath
  rw [integral_add Integrable.of_finite Integrable.of_finite,integral_const_mul,
    integral_indicator he.compl,setIntegral_const,smul_eq_mul] at hmean
  have hbad : μ.real Eᶜ ≤ δ := by
    linarith only [probReal_add_probReal_compl (μ := μ) he,hb]
  exact hmean.trans (add_le_add
    (mul_le_mul_of_nonneg_left (expected_visit_cost μ M s₀ H K x a π hr) hc)
    (mul_le_mul_of_nonneg_right hbad (show 0 ≤ T by unfold T; positivity)))

end BanditRLProof.RL.TabularExploration
