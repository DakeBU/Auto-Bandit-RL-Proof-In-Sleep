import BanditRLProof.OnlineExponentialChord
import BanditRLProof.OnlineOriginCost
import Mathlib.Tactic

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
A signed action from an exponential chord and the one-step discount.
-/

open Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine BanditRL.OnlineDeviation BanditRL.OnlineOrigin
noncomputable section
namespace BanditRL.OnlineLower

def tiltLevel (L ε a : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  ε * Real.exp (a*s - t*((a*L)^2/2))

def tiltAction (L ε a : ℝ) (t : ℕ) (s : ℝ) : ℝ :=
  -(tiltLevel L ε a (t+1) s * (Real.sinh (a*L)/L))

theorem tilt_shift (L ε a : ℝ) (t : ℕ) (s g : ℝ) :
    tiltLevel L ε a (t+1) (s+g) = tiltLevel L ε a (t+1) s * Real.exp (a*g) := by
  unfold tiltLevel
  rw [mul_assoc, ← Real.exp_add]
  congr 2
  ring

theorem tilt_time (L ε a : ℝ) (t : ℕ) (s : ℝ) :
    tiltLevel L ε a (t+1) s * Real.exp ((a*L)^2/2) = tiltLevel L ε a t s := by
  unfold tiltLevel
  rw [mul_assoc, ← Real.exp_add]
  push_cast
  congr 2
  ring

theorem tilt_step (L ε a : ℝ) (hL : 0 < L) (he : 0 ≤ ε) (t : ℕ) (s g : ℝ) (hg : |g| ≤ L) :
    tiltLevel L ε a (t+1) (s+g) + g * tiltAction L ε a t s ≤ tiltLevel L ε a t s := by
  have h0 : 0 ≤ tiltLevel L ε a (t+1) s := by unfold tiltLevel; positivity
  have h := (exp_chord L g a hL hg).trans
    (add_le_add_left (Real.cosh_le_exp_half_sq (a*L)) _)
  rw [tilt_shift, ← tilt_time L ε a t s]
  unfold tiltAction
  linarith only [mul_le_mul_of_nonneg_left h h0]

end BanditRL.OnlineLower
