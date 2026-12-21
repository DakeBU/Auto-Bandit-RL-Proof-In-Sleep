import BanditRLProof.OnlineLambert
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
Orabona, arXiv 1912.13213v10, Appendix A.2.1, pp. 291–292. The positive-argument identities and the family of
power and logarithmic estimates in (A.2), (A.3) and the proof of Theorem A.6.
-/

open Filter
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem lambert_identities :
  ∀ x : ℝ≥0, 0 < x →
    let w : ℝ := lambertW x
    0 < w ∧ Real.exp (w/2) = Real.sqrt ((x:ℝ)/w) ∧
    w = Real.log ((x:ℝ)/w) ∧ Real.log x = w + Real.log w := by
  intro x hx w
  have hx' : 0 < (x:ℝ) := hx
  have he : w * Real.exp w = (x:ℝ) := (lambertW_spec x).1
  have hw : 0 < w := by
    by_contra! h
    exact hx'.not_ge (he ▸ mul_nonpos_of_nonpos_of_nonneg h (Real.exp_pos w).le)
  have hd : (x:ℝ) / w = Real.exp w := (div_eq_iff hw.ne').mpr (by rw [mul_comm,he])
  rw [hd,Real.log_exp]
  refine ⟨hw,?_,rfl,?_⟩
  · rw [show Real.exp w = Real.exp (w/2)^2 by rw [← Real.exp_nat_mul];push_cast;ring_nf,
      Real.sqrt_sq (Real.exp_pos _).le]
  · rw [← he,Real.log_mul hw.ne' (Real.exp_pos w).ne',Real.log_exp,add_comm]

theorem lambert_powers :
  ∀ (x : ℝ≥0) (a : ℝ), 0 < x → 0 < a →
    let w : ℝ := lambertW x
    w ≤ (1/(a*Real.exp 1))^(1/(1+a)) * (x:ℝ)^(a/(1+a)) ∧
      1/(1+a) * Real.log (a*Real.exp 1*x) ≤ w := by
  intro x a hx ha w
  have hx' : 0 < (x:ℝ) := hx
  obtain ⟨hw,_,_,he⟩ := lambert_identities x hx
  change 0 < w at hw
  change Real.log x = w + Real.log w at he
  have hl := Real.log_le_sub_one_of_pos (mul_pos ha hw)
  rw [Real.log_mul ha.ne' hw.ne'] at hl
  constructor
  · rw [← Real.log_le_log_iff hw (by positivity),Real.log_mul (by positivity) (by positivity),
      Real.log_rpow (by positivity) _,Real.log_rpow hx' _,one_div (a * Real.exp 1),Real.log_inv,
      Real.log_mul ha.ne' (Real.exp_pos _).ne',Real.log_exp,he]
    field_simp
    linarith
  · rw [Real.log_mul (by positivity) hx'.ne',Real.log_mul ha.ne' (Real.exp_pos _).ne',
      Real.log_exp,he,one_div,inv_mul_le_iff₀ (by positivity)]
    linarith

end BanditRL.OnlineConvex
