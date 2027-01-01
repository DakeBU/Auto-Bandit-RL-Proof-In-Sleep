import BanditRLProof.RL.EpisodeHistory

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-75, 78-80.
Relate true occupancy averages to observations with costs fixed before the episode.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem pair_occupancy {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (k h : ℕ) (hk : k < K) (hh : h < H)
    (f : Ω → Fin S × Fin A → ℝ) (hf : knownBefore H k x a π f) :
    (∫ ω, f ω (x ω k h,a ω k h) ∂μ) =
      ∫ ω, ∫ p, f ω p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h ∂μ := by
  have hu := state_occupancy μ M s₀ H K x a π hr k h hk hh.le _
    (known_policy_test H k h x a π hh f hf)
  simp_rw [((hr k hk).2 h hh).1]
  refine hu.trans (integral_congr_ae (Filter.Eventually.of_forall ?_))
  intro ω
  dsimp only
  rw [RL.BellmanRank.pairLaw, integral_map (measurable_of_finite _).aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]

theorem visits_known {S A : ℕ} {Ω : Type*} (H k h : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A) (hh : h < H) :
    knownBefore H k x a π (fun ω p => stageVisits (x ω) (a ω) h k p) := by
  intro ω ω' hp _
  funext p
  dsimp only
  rw [stage_visits_eq,stage_visits_eq]
  apply sum_congr rfl
  intro j hj
  obtain ⟨hx,ha,_⟩ := hp j (mem_range.mp hj) h hh
  rw [hx,ha]

theorem occupancy_price {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (k h : ℕ) (hk : k < K) (hh : h < H) :
    (∫ ω, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h ∂μ) =
      ∫ ω, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k (x ω k h,a ω k h) : ℝ) + 1) ∂μ := by
  symm
  apply pair_occupancy μ M s₀ H K x a π hr k h hk hh
    (fun ω p => 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p:ℝ)+1))
  intro ω ω' hp he
  funext p
  have hcount := congrFun (visits_known H k h x a π hh ω ω' hp he) p
  dsimp only at hcount ⊢
  rw [hcount]

theorem expected_visit_cost {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π) :
    (∫ ω, ∑ k ∈ range K, (∑ h ∈ range H, ∫ p, 1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p : ℝ) + 1)
          ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) ∂μ) ≤
      2 * H * Real.sqrt ((S:ℝ)*A*K) := by
  have he : (∫ ω, ∑ k ∈ range K, (∑ h ∈ range H, ∫ p,
      1 / Real.sqrt ((stageVisits (x ω) (a ω) h k p:ℝ)+1)
      ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) ∂μ) =
      ∫ ω, ∑ k ∈ range K, ∑ h ∈ range H,
        1 / Real.sqrt ((stageVisits (x ω) (a ω) h k (x ω k h,a ω k h):ℝ)+1) ∂μ := by
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
        integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    refine sum_congr rfl fun k hk => ?_
    rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
        integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
    exact sum_congr rfl fun h hh =>
      occupancy_price μ M s₀ H K x a π hr k h (mem_range.mp hk) (mem_range.mp hh)
  rw [he]
  refine (integral_mono Integrable.of_finite (integrable_const _)
    (fun ω => lemma_6_6 (x ω) (a ω) H K)).trans_eq ?_
  rw [integral_const,probReal_univ,one_smul]

end BanditRLProof.RL.TabularExploration
