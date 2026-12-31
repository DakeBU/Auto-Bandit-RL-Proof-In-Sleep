import BanditRLProof.RL.EpisodeOccupancy

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 73-75, 78-80.
Recover the return of a chosen policy from rewards under its true state and action laws.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem reward_by_occupancy {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (H : ℕ) (π : ℕ → Fin S → Fin A) :
    RL.BellmanRank.returnAt M H π (fun _ => measurable_of_finite _) 0 s₀ =
      ∑ h ∈ range H, ∫ p, M.r h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  let hp : ∀ i, Measurable (π i) := fun _ => measurable_of_finite _
  let V := fun i => ∫ z, RL.BellmanRank.returnAt M H π hp i z
    ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π i
  have hz : V H = 0 := by
    have h := (RL.BellmanRank.dated_return M H π hp).2.1
    simp [V,h]
  have hs : V 0 = RL.BellmanRank.returnAt M H π hp 0 s₀ := by
    rw [show V 0 = ∫ z, RL.BellmanRank.returnAt M H π hp 0 z ∂Measure.dirac s₀ by rfl,
      integral_dirac]
  rw [← hs,← sub_zero (V 0),← hz,← Finset.sum_range_sub' V H]
  refine sum_congr rfl fun h hh => sub_eq_of_eq_add ?_
  exact RL.BellmanRank.policy_mean M (Measure.dirac s₀) H π hp h (mem_range.mp hh)

theorem weighted_reward {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (k h : ℕ) (hk : k < K) (hh : h < H)
    (w : Ω → ℝ) (hw : knownBefore H k x a π w) :
    (∫ ω, w ω * M.r h (x ω k h,a ω k h) ∂μ) =
      ∫ ω, w ω * (∫ p, M.r h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) (π ω k) h) ∂μ := by
  have he := pair_occupancy μ M s₀ H K x a π hr k h hk hh (fun ω p => w ω * M.r h p)
    (by
      intro ω ω' hs he
      dsimp only
      rw [hw ω ω' hs he])
  simp_rw [integral_const_mul] at he
  exact he

theorem expected_episode_reward {S A : ℕ} {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (H K : ℕ)
    (x : Ω → ℕ → ℕ → Fin S) (a : Ω → ℕ → ℕ → Fin A) (π : Ω → ℕ → ℕ → Fin S → Fin A)
    (hr : followsModel μ M s₀ H K x a π)
    (k : ℕ) (hk : k < K) (w : Ω → ℝ) (hw : knownBefore H k x a π w) :
    (∫ ω, w ω * RL.BellmanRank.returnAt M H (π ω k) (fun _ => measurable_of_finite _) 0 s₀ ∂μ) =
      ∫ ω, w ω * (∑ h ∈ range H, M.r h (x ω k h,a ω k h)) ∂μ := by
  simp_rw [reward_by_occupancy M s₀ H, mul_sum]
  rw [integral_finset_sum _ (fun _ _ => Integrable.of_finite),
      integral_finset_sum _ (fun _ _ => Integrable.of_finite)]
  exact sum_congr rfl fun h hh =>
    (weighted_reward μ M s₀ H K x a π hr k h hk (mem_range.mp hh) w hw).symm

end BanditRLProof.RL.TabularExploration
