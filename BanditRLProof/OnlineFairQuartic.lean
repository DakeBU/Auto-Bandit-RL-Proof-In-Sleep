import BanditRLProof.OnlineQuarticMargin

/-!
Francesco Orabona, arXiv 1912.13213v10, Theorem 5.5, pp. 54–55.
Reflect the bound across the fair coin and rescale it to the two exponential factors in Theorem 5.5.
-/

open BanditRLProof.KLUCB
noncomputable section
namespace BanditRL.OnlineBinomial

theorem fair_kl_quartic (x : ℝ) (hx : |x| ≤ 1/2) :
    bernoulliKLCore (1/2+x) (1/2) ≤ 2 * x^2 + 31/10 * x^4 := by
  rw [fair_entropy_gap]
  have heq : Real.binEntropy (1/2+x) = Real.binEntropy (1/2+|x|) := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ← sub_eq_add_neg, one_div]
    exact Real.binEntropy_two_inv_add x
  rw [heq]
  have h := quartic_margin_nonneg (1/2+|x|) ⟨by linarith [abs_nonneg x], by linarith⟩
  rw [quarticMargin, add_sub_cancel_left, show |x|^4 = x^4 by
    rw [show (4:ℕ) = 2*2 from rfl, pow_mul, sq_abs, ← pow_mul], sq_abs] at h
  linarith

theorem fair_kl_quartic_exp (n q : ℝ) (hn : 0 < n) (hq : 0 ≤ q) (h : q ≤ n/2) :
    Real.exp (n * bernoulliKLCore (1/2+q/n) (1/2)) ≤
      Real.exp (2 * q^2/n + 31/10 * q^4/n^3) := by
  have hx : |q/n| ≤ 1/2 := by
    rw [abs_of_nonneg (div_nonneg hq hn.le), div_le_iff₀ hn]
    linarith
  apply Real.exp_le_exp.mpr
  calc
    _ ≤ n * (2 * (q/n)^2 + 31/10 * (q/n)^4) :=
      mul_le_mul_of_nonneg_left (fair_kl_quartic _ hx) hn.le
    _ = _ := by field_simp

end BanditRL.OnlineBinomial
