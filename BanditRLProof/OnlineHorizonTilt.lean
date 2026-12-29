import BanditRLProof.OnlineTiltRegret
import BanditRLProof.OnlineBudgetLimit
import Mathlib.Tactic

/-!
Independent scalar comparison inspired by Orabona, arXiv 1912.13213v10, pp. 56–59.
Evaluate the discount and fee for a tilt chosen before the first round.
-/

open Filter Finset BanditRL.OnlineLinearization BanditRL.OnlineCombine
open scoped Topology
noncomputable section
namespace BanditRL.OnlineLower

def horizonTilt (n : ℕ) (L : ℝ) : ℝ :=
  Real.sqrt (Real.log n)/(L*Real.sqrt n)

theorem horizon_tilt_pos (n : ℕ) (hn : 1 < n) (L : ℝ) (hL : 0 < L) :
    0 < horizonTilt n L := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  unfold horizonTilt
  positivity

theorem horizon_discount (n : ℕ) (hn : 1 < n) (L : ℝ) (hL : 0 < L) :
    n*((horizonTilt n L*L)^2/2) = Real.log n/2 := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have hp : (0:ℝ) < n := zero_lt_one.trans hn'
  unfold horizonTilt
  rw [div_mul_eq_mul_div, div_pow, mul_pow, mul_pow, Real.sq_sqrt hl.le,
    Real.sq_sqrt hp.le]
  field_simp

theorem horizon_charge (n : ℕ) (hn : 1 < n) (U L ε : ℝ) (hU : 0 < U) (hL : 0 < L) (he : 0 < ε) :
    Real.log (2*U/(ε*horizonTilt n L)) =
      Real.log n/2 - Real.log (Real.log n)/2 + Real.log (2*U*L/ε) := by
  have hn' : (1:ℝ) < n := by exact_mod_cast hn
  have hl := Real.log_pos hn'
  have hp : (0:ℝ) < n := zero_lt_one.trans hn'
  have heq : 2*U/(ε*horizonTilt n L) = (2*U*L/ε)*Real.sqrt n/Real.sqrt (Real.log n) := by
    unfold horizonTilt
    field_simp
  rw [heq, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),Real.log_sqrt hp.le,Real.log_sqrt hl.le]
  ring

end BanditRL.OnlineLower
