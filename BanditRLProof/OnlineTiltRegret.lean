import BanditRLProof.OnlineTiltPath

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Use both signs and the tangent inequality to compare with any nonzero scalar.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineDeviation BanditRL.OnlineOrigin
noncomputable section
namespace BanditRL.OnlineLower

def tiltPair (L ε a : ℝ) : LinearPolicy (E := ℝ) :=
  pair (tiltSide L (ε/2) a) (tiltSide L (ε/2) (-a))

theorem tilt_paid (L ε a : ℝ) (hL : 0 < L) (he : 0 ≤ ε)
    (g : ℕ → ℝ) (T : ℕ) (hg : ∀ t < T, ‖g t‖ ≤ L) :
    linearCost (tiltPair L ε a) g 0 T + tiltLevel L (ε/2) a T |∑ i ∈ range T, g i| ≤ ε := by
  unfold tiltPair
  rw [exact_split _ _ g T 0 0 0 (by simp)]
  have h₁ := tilt_origin L (ε/2) a hL (by positivity) g T hg
  have h₂ := tilt_origin L (ε/2) (-a) hL (by positivity) g T hg
  linarith only [h₁,h₂,tilt_dominates L ε a he T (∑ i ∈ range T, g i)]

theorem tilt_safe (L ε a : ℝ) (hL : 0 < L) (he : 0 ≤ ε)
    (g : ℕ → ℝ) (T : ℕ) (hg : ∀ t < T, ‖g t‖ ≤ L) :
    linearCost (tiltPair L ε a) g 0 T ≤ ε := by
  exact (le_add_of_nonneg_right (by unfold tiltLevel; positivity)).trans
    (tilt_paid L ε a hL he g T hg)

theorem tilt_tangent (L ε a U : ℝ) (he : 0 < ε) (ha : 0 < a) (hU : 0 < U)
    (T : ℕ) (s : ℝ) :
    U*s - tiltLevel L (ε/2) a T s ≤
      U/a * (T*((a*L)^2/2) + Real.log (2*U/(ε*a)) - 1) := by
  let y := 2*U/(ε*a)
  have hy : 0 < y := by unfold y; positivity
  let v := a*s - (T:ℝ)*((a*L)^2/2) - Real.log y
  have h : tiltLevel L (ε/2) a T s = U/a * Real.exp v := by
    unfold tiltLevel v
    rw [Real.exp_sub _ (Real.log y), Real.exp_log hy]
    unfold y
    field_simp
  rw [h]
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp v) (show 0 ≤ U/a by positivity)
  refine (sub_le_sub_left ht (U*s)).trans_eq ?_
  unfold v y
  field_simp
  ring

theorem tilt_regret (L ε a : ℝ) (hL : 0 < L) (he : 0 < ε) (ha : 0 < a)
    (g : ℕ → ℝ) (T : ℕ) (hg : ∀ t < T, ‖g t‖ ≤ L) (u : ℝ) (hu : u ≠ 0) :
    linearCost (tiltPair L ε a) g u T ≤
      ε + |u|/a * (T*((a*L)^2/2) + Real.log (2*|u|/(ε*a)) - 1) := by
  let s := ∑ i ∈ range T, g i
  rw [signed_regret]
  have hi : -(s*u) ≤ |u| * |s| := by
    rw [mul_comm, ← abs_mul]
    exact neg_le_abs _
  have hp := tilt_paid L ε a hL he.le g T hg
  have ht := tilt_tangent L ε a |u| he ha (abs_pos.mpr hu) T |s|
  change linearCost (tiltPair L ε a) g 0 T - u*s ≤ _
  change linearCost (tiltPair L ε a) g 0 T + tiltLevel L (ε/2) a T |s| ≤ ε at hp
  linarith only [hi,hp,ht]

end BanditRL.OnlineLower
