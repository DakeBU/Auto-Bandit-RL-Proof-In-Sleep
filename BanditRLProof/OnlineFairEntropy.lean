import BanditRLProof.Algorithms.KLUCBBernoulli
import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 54–55.
Express the fair divergence by binary entropy and locate the change of curvature of the quartic error.
-/

open BanditRLProof.KLUCB
noncomputable section
namespace BanditRL.OnlineBinomial

def quarticMargin (p : ℝ) : ℝ :=
  Real.binEntropy p - Real.log 2 + 2 * (p - 1/2)^2 + 31/10 * (p - 1/2)^4

def quarticSlope (p : ℝ) : ℝ :=
  Real.log (1-p) - Real.log p + 4 * (p - 1/2) + 62/5 * (p - 1/2)^3

def quarticTurn : ℝ := 1/2 + Real.sqrt (53/372)

theorem fair_entropy_gap (p : ℝ) :
    bernoulliKLCore p (1/2) = Real.log 2 - Real.binEntropy p := by
  have half (x : ℝ) :
      x * Real.log (x / (1/2:ℝ)) = x * Real.log x + x * Real.log 2 := by
    by_cases h : x = 0
    · simp [h]
    rw [show x / (1/2:ℝ) = x * 2 by ring, Real.log_mul h (by norm_num : (2:ℝ) ≠ 0), mul_add]
  unfold bernoulliKLCore Real.binEntropy
  rw [show (1:ℝ) - 1/2 = 1/2 by norm_num, half, half, Real.log_inv, Real.log_inv]
  ring

theorem quartic_turn_spec :
    1/2 < quarticTurn ∧ quarticTurn < 1 ∧ (quarticTurn - 1/2)^2 = 53/372 := by
  have hlo : 0 < Real.sqrt (53/372) := by positivity
  have hhi : Real.sqrt (53/372) < 1/2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
  unfold quarticTurn
  refine ⟨by linarith, by linarith, ?_⟩
  rw [add_sub_cancel_left, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 53/372)]

theorem quartic_margin_deriv (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt quarticMargin (quarticSlope p) p := by
  have h := Real.hasDerivAt_binEntropy hp.1.ne' hp.2.ne
  have hd : HasDerivAt (fun y : ℝ => y - 1/2) 1 p := (hasDerivAt_id' p).sub_const _
  unfold quarticMargin quarticSlope
  convert (((h.sub_const (Real.log 2)).add ((hd.pow 2).const_mul 2)).add
    ((hd.pow 4).const_mul (31/10))) using 1
  norm_num
  ring

theorem quartic_slope_deriv (p : ℝ) (hp : p ∈ Set.Ioo (0:ℝ) 1) :
    HasDerivAt quarticSlope
      ((p - 1/2)^2 * (53/10 - 186/5 * (p - 1/2)^2) / (p * (1-p))) p := by
  have h0 := hp.1.ne'
  have h1 := (sub_pos.mpr hp.2).ne'
  have hd : HasDerivAt (fun y : ℝ => y - 1/2) 1 p := (hasDerivAt_id' p).sub_const _
  have hl := ((hasDerivAt_id' p).const_sub 1).log h1
  have hr := (hasDerivAt_id' p).log h0
  unfold quarticSlope
  convert (((hl.sub hr).add (hd.const_mul 4)).add
    ((hd.pow 3).const_mul (62/5))) using 1
  dsimp
  field_simp
  ring

end BanditRL.OnlineBinomial
