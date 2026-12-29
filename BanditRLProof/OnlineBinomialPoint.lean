import BanditRLProof.OnlineStirlingBounds
import BanditRLProof.OnlineBinomialEntropy
import Mathlib.Data.Nat.Choose.Basic

/-!
Orabona, arXiv 1912.13213v10, Proof of Lemma A.17, p. 298. From three strict factorial estimates
to a lower bound on one coefficient and on its fair binomial mass.
-/

open BanditRLProof.KLUCB

noncomputable section

namespace BanditRL.OnlineBinomial

theorem factorial_ratio_shape (n k j : ℕ) (hk : 0 < k) (hj : 0 < j) (h : k+j=n) :
    let L := fun t : ℕ => Real.sqrt (2*Real.pi*t) * ((t:ℝ)/Real.exp 1)^t
    L n / (Real.exp (1/12)*L k * (Real.exp (1/12)*L j)) =
      1/(Real.exp (1/6)*Real.sqrt (2*Real.pi)) *
        (((n:ℝ)/k)^k*((n:ℝ)/j)^j) * Real.sqrt ((n:ℝ)/((k:ℝ)*j)) := by
  intro L
  have hp : ((n:ℝ)/Real.exp 1)^n = (((n:ℝ)/k)^k*((n:ℝ)/j)^j) *
      (((k:ℝ)/Real.exp 1)^k*((j:ℝ)/Real.exp 1)^j) := by
    rw [mul_mul_mul_comm,← mul_pow,← mul_pow,div_mul_div_cancel₀ (by positivity : (k:ℝ) ≠ 0),
      div_mul_div_cancel₀ (by positivity : (j:ℝ) ≠ 0),← pow_add,h]
  have he : Real.exp (1/6) = Real.exp (1/12)*Real.exp (1/12) := by
    rw [← Real.exp_add]
    norm_num
  unfold L
  rw [hp,he,Real.sqrt_div (by positivity),Real.sqrt_mul (by positivity : 0 ≤ (k:ℝ))]
  simp only [Real.sqrt_mul (by positivity : 0 ≤ 2*Real.pi)]
  field_simp

theorem coefficient_lower :
  ∀ n k : ℕ, 1 ≤ k → k < n →
    let p := (k:ℝ)/n
    let r := Real.sqrt ((n:ℝ) / ((k:ℝ)*((n:ℝ)-k)))
    let z := Real.exp (-(n:ℝ) * bernoulliKLCore p (1/2))
    2^n / (Real.exp (1/6) * Real.sqrt (2 * Real.pi)) * z * r < (n.choose k : ℝ) ∧
      (1/3:ℝ) * z * r < (1/2:ℝ)^n * (n.choose k : ℝ) := by
  intro n k hk hkn p r z
  let j := n-k
  let L := fun t : ℕ => Real.sqrt (2*Real.pi*t) * ((t:ℝ)/Real.exp 1)^t
  have ht : k+j=n := Nat.add_sub_of_le hkn.le
  have hj : 0 < j := Nat.sub_pos_of_lt hkn
  have hn : 0 < n := by omega
  have hL (t : ℕ) (hh : 0 < t) : 0 < L t := by unfold L;positivity
  have hu : L n / (Real.exp (1/12)*L k * (Real.exp (1/12)*L j)) < (n.choose k:ℝ) := by
    have hpos : 0 < (n.choose k:ℝ) := by exact_mod_cast Nat.choose_pos hkn.le
    have he : (n.choose k:ℝ) * ((k.factorial:ℝ)*j.factorial) = (n.factorial:ℝ) := by
      rw [← mul_assoc]
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkn.le
    rw [div_lt_iff₀ (mul_pos (mul_pos (Real.exp_pos _) (hL k hk))
      (mul_pos (Real.exp_pos _) (hL j hj)))]
    refine lt_trans (factorial_bounds n hn).1 ?_
    rw [← he]
    exact mul_lt_mul_of_pos_left
      ((mul_lt_mul_of_pos_right (factorial_bounds k hk).2 (by positivity : 0 < (j.factorial:ℝ))).trans
        (mul_lt_mul_of_pos_left (factorial_bounds j hj).2 (mul_pos (Real.exp_pos _) (hL k hk)))) hpos
  rw [factorial_ratio_shape n k j hk hj ht,entropy_power n k hk hkn] at hu
  have hr : r = Real.sqrt ((n:ℝ) / ((k:ℝ)*j)) := by
    unfold r j
    rw [Nat.cast_sub hkn.le]
  rw [← hr] at hu
  let c := Real.exp (1/6) * Real.sqrt (2*Real.pi)
  change 1/c * (2^n * z) * r < (n.choose k:ℝ) at hu
  refine ⟨by convert hu using 1; unfold c;ring,?_⟩
  have hzr : 0 < z*r := by rw [hr];unfold z;positivity
  calc
    _ < 1/c * (z*r) := by
      rw [mul_assoc]
      exact mul_lt_mul_of_pos_right third_margin hzr
    _ = (1/2:ℝ)^n * (1/c * (2^n * z) * r) := by
      rw [one_div (2:ℝ),inv_pow]
      field_simp
    _ < _ := mul_lt_mul_of_pos_left hu (by positivity)

end BanditRL.OnlineBinomial
