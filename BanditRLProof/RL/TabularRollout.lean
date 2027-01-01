import BanditRLProof.RL.TabularGreedy
import BanditRLProof.RL.PolicyMean
import BanditRLProof.RL.DatedStateLaw

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 75, 78.
Recover the exact state and action law from true trajectories and sum one-step inequalities.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

theorem pair_from_path {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A) (hp : ∀ i, Measurable (π i)) (h : ℕ) :
    (RL.BellmanRank.rolloutLaw M (Measure.dirac s₀) π hp).map (fun w => (w h,π h (w h))) =
      RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  have hm : Measurable (fun s => (s,π h s)) := measurable_of_finite _
  rw [RL.BellmanRank.pairLaw, ← (RL.BellmanRank.dated_state_law M
    (Measure.dirac s₀) π hp).2 h, Measure.map_map hm
      (measurable_pi_apply h)]
  rfl

theorem average_step {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A) (h : ℕ)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (hs : ∀ s, v h s ≤ c h (s,π h s) + ∫ z, v (h+1) z ∂M.P h (s,π h s)) :
    (∫ z, v h z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π h) -
      (∫ z, v (h+1) z ∂RL.BellmanRank.stateLaw M (Measure.dirac s₀) π (h+1)) ≤
      ∫ p, c h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  have hm : Measurable (fun s => (s,π h s)) := measurable_of_finite _
  have hp (i : ℕ) : Measurable (π i) := measurable_of_finite _
  let μ := Measure.dirac s₀
  haveI := (RL.BellmanRank.occupancy_laws M μ π hp h).1
  haveI := (RL.BellmanRank.occupancy_laws M μ π hp h).2.1
  haveI := (RL.BellmanRank.occupancy_laws M μ π hp (h+1)).1
  rw [RL.BellmanRank.next_mean M μ π hp h (v (h+1)) Integrable.of_finite, sub_le_iff_le_add,
    ← integral_add Integrable.of_finite Integrable.of_finite]
  rw [RL.BellmanRank.pairLaw,integral_map hm.aemeasurable
    (measurable_of_finite _).aestronglyMeasurable]
  exact integral_mono Integrable.of_finite Integrable.of_finite hs

theorem telescope_cost (H : ℕ) (u w : ℕ → ℝ) (ht : u H = 0)
    (hs : ∀ h < H, u h - u (h+1) ≤ w h) :
    u 0 ≤ ∑ h ∈ range H, w h := by
  have ht' := sum_range_sub' u H
  rw [ht, sub_zero] at ht'
  rw [← ht']
  exact sum_le_sum fun h hh => hs h (mem_range.mp hh)

theorem episode_unroll {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S) (π : ℕ → Fin S → Fin A) (H : ℕ)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ) (ht : ∀ s, v H s = 0)
    (hs : ∀ h < H, ∀ s, v h s ≤ c h (s,π h s) + ∫ z, v (h+1) z ∂M.P h (s,π h s)) :
    v 0 s₀ ≤ ∑ h ∈ range H, ∫ p, c h p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π h := by
  let μ := Measure.dirac s₀
  have e := telescope_cost H
    (fun h => ∫ z, v h z ∂RL.BellmanRank.stateLaw M μ π h)
    (fun h => ∫ p, c h p ∂RL.BellmanRank.pairLaw M μ π h)
    (by simp [ht]) (fun h hh => average_step M s₀ π h v c (hs h hh))
  dsimp only at e
  rw [RL.BellmanRank.stateLaw, show μ = Measure.dirac s₀ from rfl, integral_dirac] at e
  exact e

end BanditRLProof.RL.TabularExploration
