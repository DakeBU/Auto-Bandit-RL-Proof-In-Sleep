import BanditRLProof.RL.WeightedEpisode

/-!
Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, Chapter 6, pp. 82-83.
Start a weighted rollout at any date and state, including a state outside the original support.
-/

open Finset BanditRLProof BanditRLProof.StageControl MeasureTheory

noncomputable section

namespace BanditRLProof.RL.TabularExploration

def restartModel {S A : ℕ} (M : Model (Fin S) (Fin A)) (h : ℕ) : Model (Fin S) (Fin A) where
  P j := M.P (h+j)
  prob j := M.prob (h+j)
  r j := M.r (h+j)
  meas j := M.meas (h+j)
  bounds j := M.bounds (h+j)

def optimismGap {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (h : ℕ) (s : Fin S) : ℝ :=
  calendarValue M H b P h s - envelope (atStage M H h) s

theorem weighted_episode {S A : ℕ} (M : Model (Fin S) (Fin A)) (s₀ : Fin S)
    (π : ℕ → Fin S → Fin A) (T : ℕ) (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (u : ℝ) (hu : 0 ≤ u) (ht : ∀ s, v T s = 0)
    (hs : ∀ j < T, ∀ s, v j s ≤ c j (s,π j s) + u * ∫ z, v (j+1) z ∂M.P j (s,π j s)) :
    v 0 s₀ ≤ ∑ j ∈ range T, u^j * ∫ p, c j p ∂RL.BellmanRank.pairLaw M (Measure.dirac s₀) π j := by
  have e := episode_unroll M s₀ π T (fun j z => u^j * v j z)
    (fun j p => u^j * c j p) (fun z => by simp only [ht, mul_zero])
    (fun j hj z => scaled_step M π v c u hu j z (hs j hj z))
  simpa only [pow_zero, one_mul, integral_const_mul] using e

theorem weighted_tail {S A : ℕ} (M : Model (Fin S) (Fin A)) (π : ℕ → Fin S → Fin A)
    (H h : ℕ) (hH : 0 < H) (hh : h ≤ H) (s : Fin S)
    (v : ℕ → Fin S → ℝ) (c : ℕ → Fin S × Fin A → ℝ)
    (ht : ∀ z, v H z = 0) (hc : ∀ i < H, ∀ p, 0 ≤ c i p)
    (hs : ∀ i < H, ∀ z, v i z ≤ c i (z,π i z) +
      (1 + (H:ℝ)⁻¹) * ∫ y, v (i+1) y ∂M.P i (z,π i z)) :
    let a := fun j => ∫ p, c (h+j) p ∂RL.BellmanRank.pairLaw
      (restartModel M h) (Measure.dirac s) (fun i => π (h+i)) j
    v h s ≤ ∑ j ∈ range (H-h), (1 + (H:ℝ)⁻¹)^j * a j ∧
    (∑ j ∈ range (H-h), (1 + (H:ℝ)⁻¹)^j * a j) ≤ Real.exp 1 * ∑ j ∈ range (H-h), a j := by
  intro a
  let M' := restartModel M h
  let π' := fun i => π (h+i)
  let u := 1 + (H:ℝ)⁻¹
  have hj (j : ℕ) (hj : j < H-h) : h+j < H := by omega
  constructor
  · have e := weighted_episode M' s π' (H-h) (fun j => v (h+j))
      (fun j => c (h+j)) u (by unfold u; positivity)
      (fun z => by simp only [Nat.add_sub_of_le hh, ht])
      (fun j hj' z => by
        change v (h+j) z ≤ c (h+j) (z,π (h+j) z) +
          u * ∫ y, v (h+(j+1)) y ∂M.P (h+j) (z,π (h+j) z)
        rw [← Nat.add_assoc]
        exact hs (h+j) (hj j hj') z)
    exact e
  · exact power_cost_sum H (H-h) hH (Nat.sub_le _ _) a fun j hmem =>
      integral_nonneg (fun p => hc (h+j) (hj j hmem) p)

theorem terminal_gap {S A : ℕ} [NeZero A] (M : Model (Fin S) (Fin A)) (H : ℕ) (b : ℕ → Fin S × Fin A → ℝ)
    (P : ℕ → Fin S × Fin A → Fin S → ℝ) (s : Fin S) :
    optimismGap M H b P H s = 0 := by
  unfold optimismGap
  rw [calendar_end]
  have ht : envelope (atStage M H H) s = 0 := by simp [atStage,bell,envelope]
  rw [ht,sub_zero]

end BanditRLProof.RL.TabularExploration
