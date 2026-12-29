import BanditRLProof.OnlineTiltChord

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Pay for the potential on each prefix and compare the two signs.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineDeviation BanditRL.OnlineOrigin
noncomputable section
namespace BanditRL.OnlineLower

def tiltSide (L ε a : ℝ) : LinearPolicy (E := ℝ) :=
  fun t past => tiltAction L ε a t (∑ i, past i)

theorem tilt_play (L ε a : ℝ) (g : ℕ → ℝ) (t : ℕ) :
    linearRun (tiltSide L ε a) g t = tiltAction L ε a t (∑ i ∈ range t, g i) := by
  change tiltAction L ε a t (∑ i : Fin t, g i.val) = _
  rw [Fin.sum_univ_eq_sum_range]

theorem tilt_origin (L ε a : ℝ) (hL : 0 < L) (he : 0 ≤ ε)
    (g : ℕ → ℝ) (T : ℕ) (hg : ∀ t < T, ‖g t‖ ≤ L) :
    linearCost (tiltSide L ε a) g 0 T + tiltLevel L ε a T (∑ i ∈ range T, g i) ≤ ε := by
  rw [null_cost]
  induction T with
  | zero => simp [tiltLevel]
  | succ t ih =>
    rw [sum_range_succ, sum_range_succ, tilt_play]
    have h := tilt_step L ε a hL he t (∑ i ∈ range t, g i) (g t)
      (by simpa only [Real.norm_eq_abs] using hg t (by omega))
    have hi := ih (fun i hi => hg i (by omega))
    simp only [show ∀ x y : ℝ, inner ℝ x y = y * x from fun _ _ => rfl] at hi ⊢
    linarith only [hi,h]

theorem tilt_dominates (L ε a : ℝ) (he : 0 ≤ ε) (T : ℕ) (s : ℝ) :
    tiltLevel L (ε/2) a T |s| ≤ tiltLevel L (ε/2) a T s + tiltLevel L (ε/2) (-a) T s := by
  rcases le_total 0 s with hp | hn
  · rw [abs_of_nonneg hp]
    exact le_add_of_nonneg_right (by unfold tiltLevel; positivity)
  · rw [abs_of_nonpos hn]
    have h : tiltLevel L (ε/2) a T (-s) = tiltLevel L (ε/2) (-a) T s := by
      unfold tiltLevel
      congr 2
      ring
    rw [h]
    exact le_add_of_nonneg_left (by unfold tiltLevel; positivity)

end BanditRL.OnlineLower
