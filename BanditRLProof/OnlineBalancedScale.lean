import BanditRLProof.OnlineGroupRegression
/-!
Orabona v10, Section 7.7, printed p. 117. Conditional correction of the parameter substitution.
The premise includes the preceding regret estimate and two norm bounds.
-/

open Finset
open scoped InnerProductSpace
noncomputable section
namespace BanditRL.OnlineLearning.GroupNorm

/-- Exponent proposed for the logarithmic dependence on the group count. -/
def groupExponent (n : ℕ) := max (2 * Real.log n) 2

/-- Final dimension coefficient in the source display. -/
def groupCoefficient (n : ℕ) := max (Real.sqrt (2 * Real.exp 1 * Real.log n)) 2

/-- Corrected choice with a square root on the exponent. -/
def balancedScale (n : ℕ) (L : ℝ) :=
  Real.sqrt (groupExponent n) * L * (n:ℝ) ^ (1 / groupExponent n)

theorem exponent_large {n : ℕ} (hn : 3 ≤ n) : 1 < Real.log n := by
  rw [← Real.exp_lt_exp, Real.exp_log (by positivity)]
  exact Real.exp_one_lt_three.trans_le (by exact_mod_cast hn)

theorem factor_value (n : ℕ) (hn : 2 ≤ n) :
    Real.sqrt (groupExponent n) * (n:ℝ) ^ (1 / groupExponent n) = groupCoefficient n := by
  rcases hn.eq_or_lt with h|h
  · subst n
    unfold groupExponent groupCoefficient
    push_cast
    rw [log_factor, max_eq_right (by linarith [Real.log_two_lt_d9] :
      2 * Real.log 2 ≤ 2), ← Real.sqrt_eq_rpow, Real.mul_self_sqrt (by norm_num)]
  · have hl : 1 < Real.log n := exponent_large h
    have hq : groupExponent n = 2 * Real.log n := max_eq_left (by linarith)
    have hr : (n:ℝ) ^ (1 / groupExponent n) = Real.sqrt (Real.exp 1) := by
      rw [Real.rpow_def_of_pos (by positivity),Real.sqrt_eq_rpow,
        Real.rpow_def_of_pos (Real.exp_pos _), Real.log_exp,hq]
      congr 1
      have hnz : Real.log n ≠ 0 := by linarith
      field_simp
    have ht : 2 ≤ Real.sqrt (2 * Real.exp 1 * Real.log n) := by
      have he : 2 ≤ Real.exp 1 := by linarith [Real.add_one_le_exp 1]
      have hpos : 0 < Real.log n := by linarith
      apply (Real.le_sqrt (by norm_num) (by positivity)).mpr
      nlinarith [mul_le_mul_of_nonneg_left hl.le (Real.exp_pos 1).le]
    rw [hr,hq,groupCoefficient,max_eq_left ht,← Real.sqrt_mul (by linarith)]
    congr 1
    ring

theorem balanced_identity :
  ∀ (n : ℕ) (L : ℝ), 2 ≤ n → 0 < L →
    let q := groupExponent n
    let α := balancedScale n L
    0 < α ∧ α = L * groupCoefficient n ∧
      q * (L^2 * ((n:ℝ) ^ (1/q))^2) / α = α := by
  intro n L hn hL q α
  have hq : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_right _ _)
  have ha : 0 < α := by
    change 0 < Real.sqrt q * L * (n:ℝ) ^ (1/q)
    positivity
  refine ⟨ha,?_,?_⟩
  · rw [← factor_value n hn]
    unfold α balancedScale
    ring
  · rw [div_eq_iff ha.ne',← sq]
    change _ = (Real.sqrt q * L * (n:ℝ) ^ (1 / q))^2
    rw [mul_pow,mul_pow,Real.sq_sqrt hq.le]
    ring

theorem corrected_tuning :
  ∀ (n T : ℕ) (L V B M R : ℝ), 2 ≤ n → 0 < L →
    let q := groupExponent n
    let α := balancedScale n L
    V ≤ B^2 → M ≤ L^2 * ((n:ℝ) ^ (1/q))^2 →
    R ≤ α * Real.sqrt T / 2 * V + q * Real.sqrt T / α * M →
      R ≤ L * groupCoefficient n * (B^2 / 2 + 1) * Real.sqrt T := by
  intro n T L V B M R hn hL q α hv hm hR
  obtain ⟨ha,he,hb⟩ := balanced_identity n L hn hL
  have hq : 0 < q := lt_of_lt_of_le (by norm_num : (0:ℝ) < 2) (le_max_right _ _)
  have hp : 0 < α := ha
  calc
    _ ≤ _ := hR
    _ ≤ α * Real.sqrt T / 2 * B^2 +
        q * Real.sqrt T / α * (L^2 * ((n:ℝ) ^ (1/q))^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hv (by positivity))
        (mul_le_mul_of_nonneg_left hm (by positivity))
    _ = α * Real.sqrt T / 2 * B^2 +
        q * (L^2 * ((n:ℝ) ^ (1/q))^2) / α * Real.sqrt T := by ring
    _ = _ := by
      change q * (L^2 * ((n:ℝ) ^ (1/q))^2) / α = α at hb
      change α = L * groupCoefficient n at he
      rw [hb,he]
      ring

end BanditRL.OnlineLearning.GroupNorm
