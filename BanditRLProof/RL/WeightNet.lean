import BanditRLProof.RL.VolumeCover

/-!
Agarwal et al., June 27, 2026. An internal cover for the two weights in Lemma A.19(1), pp. 197–198.
Keep all centers in the admissible class and account for the ordered pairs.
-/

open Set Metric
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering

noncomputable section

namespace BanditRLProof.RL.UniformLoss

theorem pair_net :
  ∀ {d : ℕ} (C : Set (EuclideanSpace ℝ (Fin d))) (W p : ℝ) (m : ℕ),
    C.Nonempty → 0 ≤ W → (∀ w ∈ C, ‖w‖ ≤ W) → 0 < m → 0 < p →
    ∃ N : Finset (EuclideanSpace ℝ (Fin d)),
      N.Nonempty ∧ (N : Set _) ⊆ C ∧
      (∀ w ∈ C, ∃ u ∈ N, dist w u ≤ 1/(2*(m:ℝ))) ∧
      (N.card : ℝ) ≤ (1 + 4 * W * m)^d ∧
      Real.log (2 * (N.card : ℝ)^2 / p) ≤
        2 * (d:ℝ) * Real.log (1 + 4 * W * m) + Real.log (2/p) := by
  intro d C W p m hc hw hs hm hp
  let ε : ℝ≥0 := ⟨1/(2*(m:ℝ)),by positivity⟩
  have hε : 0 < ε := by
    change 0 < (1:ℝ)/(2*m)
    positivity
  have hsub : C ⊆ closedBall 0 W := by
    intro w h
    rw [mem_closedBall,dist_zero_right]
    exact hs w h
  obtain ⟨N,hn,hcover,hsize⟩ := (volume_cover C W hw hsub ε hε).1
  have hd : ∀ w ∈ C, ∃ u ∈ N, dist w u ≤ 1/(2*(m:ℝ)) :=
    ((internal_cover C ε).1 _).mp hcover
  obtain ⟨w,h⟩ := hc
  obtain ⟨v,hv,_⟩ := hd w h
  have hne : N.Nonempty := ⟨v,hv⟩
  have hk : 0 < (N.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hne
  have hscale : 2 * W / (ε:ℝ) = 4 * W * m := by
    change 2 * W / (1 / (2*(m:ℝ))) = _
    field_simp
    ring
  rw [hscale,finrank_euclideanSpace_fin] at hsize
  refine ⟨N,hne,hn,hd,hsize,?_⟩
  have hbase : 0 < 1 + 4 * W * m := by positivity
  have hl := Real.log_le_log hk hsize
  rw [Real.log_pow] at hl
  rw [show 2 * (N.card:ℝ)^2 / p = (N.card:ℝ)^2 * (2/p) by ring,
    Real.log_mul (by positivity) (by positivity),Real.log_pow]
  push_cast
  linarith

end BanditRLProof.RL.UniformLoss
