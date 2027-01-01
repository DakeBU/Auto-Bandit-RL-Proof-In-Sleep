import BanditRLProof.OnlineWeightedLeader
import BanditRLProof.OnlineBregmanProximal
import Mathlib.Tactic

/-!
Orabona, arXiv 1912.13213v10, Chapter 6, pp. 86–87, with the base domain on pp. 63–64.
Bound the shifted fee and pay for movement with one entropy term.
-/

open Finset BanditRL.OnlineGamma BanditRL.OnlineBregman

noncomputable section

namespace BanditRL.OnlineEntropy

def scaledFee (η c g : ℝ) : ℝ := g + η * g ^ 2 / c

theorem scale_shift_size {η c g : ℝ} (hη : 0 ≤ η) (hc : 0 < c) (hg : |g| ≤ c) :
    |scaledFee η c g| ≤ |g| * (1 + η) := by
  have h : 0 ≤ η * g ^ 2 / c := by positivity
  have he : η * g ^ 2 / c ≤ |g| * η := by
    rw [div_le_iff₀ hc,← sq_abs g,pow_two]
    nlinarith only [mul_le_mul_of_nonneg_left hg (mul_nonneg hη (abs_nonneg g))]
  calc
    _ ≤ |g| + |η * g ^ 2 / c| := abs_add_le _ _
    _ ≤ _ := by rw [abs_of_nonneg h]; linarith

theorem scale_log_floor {a : ℝ} (ha : |a| ≤ 1/5) :
    -a - a ^ 2 ≤ Real.log (1 - a) := by
  have h := (abs_le.mp ha).2
  have hx : 0 < 1 - a := by linarith
  have hy : 0 < 1 - a/2 := by linarith
  have h₁ := Real.log_le_sub_one_of_pos (div_pos one_pos hy)
  have h₂ := Real.log_le_sub_one_of_pos (div_pos hy hx)
  rw [Real.log_div one_ne_zero hy.ne',Real.log_one] at h₁
  rw [Real.log_div hy.ne' hx.ne'] at h₂
  have h₃ : 1 / (1-a/2) + (1-a/2) / (1-a) ≤ 2 + a + a^2 := by
    have eq : (2 + a + a^2) - (1 / (1-a/2) + (1-a/2) / (1-a)) =
        a^2 * (1/4 - a + a^2/2) / ((1-a/2) * (1-a)) := by
      have hw : 0 < 2-a := by linarith
      rw [show 1-a/2 = (2-a)/2 by ring]
      field_simp
      ring
    exact sub_nonneg.mp (eq.symm ▸
      div_nonneg (mul_nonneg (sq_nonneg a)
        (by nlinarith [sq_nonneg a] : 0 ≤ 1/4 - a + a^2/2)) (mul_pos hy hx).le)
  linarith

theorem scale_move_charge {η c g x y : ℝ} (hη : 0 < η) (hu : η ≤ 1/5)
    (hc : 0 < c) (hg : |g| ≤ c) (hx : 0 < x) (hy : 0 < y) :
    η * g * x - η * scaledFee η c g * y ≤ c * (y * Real.log (y/x) - y + x) := by
  let a := η*g/c
  have ha : |a| ≤ 1/5 := by
    dsimp [a]
    rw [abs_div,abs_mul,abs_of_pos hc,abs_of_pos hη,div_le_iff₀ hc]
    exact mul_le_mul hu hg (abs_nonneg _) (by norm_num)
  have he : 0 < 1-a := by linarith [(abs_le.mp ha).2]
  have hz := mul_pos hx he
  have hm : 0 ≤ y * Real.log (y/(x*(1-a))) - y + x*(1-a) := by
    by_cases eq : y = x*(1-a)
    · rw [eq,div_self hz.ne',Real.log_one]; linarith
    exact (KLBoundary.atom_positive y _ hy.le hz eq).le
  rw [Real.log_div hy.ne' hz.ne',Real.log_mul hx.ne' he.ne'] at hm
  have ht : a*x - (a+a^2)*y ≤ y * Real.log (y/x) - y + x := by
    rw [Real.log_div hy.ne' hx.ne']
    nlinarith only [hm,mul_le_mul_of_nonneg_right (scale_log_floor ha) hy.le]
  apply le_trans _ (mul_le_mul_of_nonneg_left ht hc.le)
  apply le_of_eq
  dsimp [a,scaledFee]
  field_simp

end BanditRL.OnlineEntropy
