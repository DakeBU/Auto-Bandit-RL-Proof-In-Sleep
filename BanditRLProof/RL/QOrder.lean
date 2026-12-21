import BanditRLProof.RL.QUniform

/-!
Agarwal et al., June 27, 2026. A comparison for the Q rate in Lemma A.20, p. 198. For per-feature failure
probability at most one half the repaired finite-sample radius has the stated order.
-/

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.UniformLoss

/-- Q rate with a per-index failure budget, before multiplying by a constant. -/
def qScale (d m : ℕ) (W H q : ℝ) : ℝ :=
  H * Real.sqrt (((d:ℝ) * Real.log (1 + W * m) + Real.log (1/q)) / m)

theorem log_budget (x q : ℝ) (hx : 0 ≤ x) (hq : 0 < q) (hq' : q ≤ 1/2) :
    Real.log (1+4*x) ≤ 4 * Real.log (1+x) ∧
    1/2 ≤ Real.log (1/q) ∧ Real.log (2/q) ≤ 2 * Real.log (1/q) := by
  have hpow : 1 + 4*x ≤ (1+x)^4 := by
    calc
      _ ≤ (1+2*x)^2 := by nlinarith [sq_nonneg x]
      _ ≤ ((1+x)^2)^2 := by gcongr; nlinarith [sq_nonneg x]
      _ = _ := by ring
  have hl := Real.log_le_log (by positivity) hpow
  rw [Real.log_pow] at hl
  push_cast at hl
  have hdiv : (2:ℝ) ≤ 1/q := (le_div_iff₀ hq).mpr (by linarith)
  have ht := Real.log_le_log (by norm_num : (0:ℝ) < 2) hdiv
  have hhalf := Real.log_le_sub_one_of_pos (by norm_num : 0 < (1:ℝ)/2)
  rw [one_div,Real.log_inv] at hhalf
  refine ⟨hl,by linarith,?_⟩
  rw [show 2/q = 2*(1/q) by ring, Real.log_mul (by norm_num) (by positivity)]
  linarith

theorem q_rate :
  ∀ (d m : ℕ) (W H q : ℝ),
    0 < m → 0 ≤ W → 1 ≤ H → 0 < q → q ≤ 1/2 →
    qRadius d m W H q ≤ 15 * qScale d m W H q := by
  intro d m W H q hm hw hh hq hq'
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨h4,hhalf,h2⟩ := log_budget (W*m) q (by positivity) hq hq'
  rw [← mul_assoc] at h4
  let L := (d:ℝ) * Real.log (1 + W * m) + Real.log (1/q)
  have hx : 0 ≤ Real.log (1 + W * m) := Real.log_nonneg (by
    exact le_add_of_nonneg_right (by positivity))
  have hl : 1/2 ≤ L := hhalf.trans (le_add_of_nonneg_left (by positivity))
  have hl' : 0 < L := by linarith
  have ha : 2 * (2 * (d:ℝ) * Real.log (1+4*W*m) + Real.log (2/q)) ≤ 16*L := by
    unfold L
    linarith [mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  have hmain : Real.sqrt (2 * (2 * (d:ℝ) * Real.log (1+4*W*m) + Real.log (2/q)) / m)
      ≤ 4 * Real.sqrt (L/m) := by
    apply (Real.sqrt_le_sqrt (div_le_div_of_nonneg_right ha (Nat.cast_nonneg _))).trans
    rw [mul_div_assoc,Real.sqrt_mul (by norm_num : (0:ℝ) ≤ 16)]
    rw [show (16:ℝ) = 4^2 by norm_num, Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 4)]
  have hb : 2 / (m:ℝ) ≤ 3 * Real.sqrt (L/m) := by
    rw [← div_le_iff₀' (by norm_num : (0:ℝ) < 3),Real.le_sqrt (by positivity)
      (by positivity)]
    field_simp
    nlinarith [mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m : (0:ℝ) ≤ m)]
  have hb' : 2 / (m:ℝ) ≤ 3*H * Real.sqrt (L/m) := by
    apply hb.trans
    gcongr
    linarith
  unfold qRadius qScale
  change _ ≤ 15 * (H * Real.sqrt (L/m))
  linarith [mul_le_mul_of_nonneg_left hmain (by positivity : 0 ≤ 3*H)]

end BanditRLProof.RL.UniformLoss
