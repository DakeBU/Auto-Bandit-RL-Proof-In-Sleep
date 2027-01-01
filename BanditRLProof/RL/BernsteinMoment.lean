import BanditRLProof.RL.ThirdRemainder
import Mathlib.Probability.Moments.Variance

/-!
Agarwal et al., June 27, 2026. Lemma A.6 on p. 190. Integrate the quadratic majorant for
one bounded centered observation on any probability space.
-/

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem bounded_square {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (b : ℝ) (hm : AEMeasurable Y P)
    (hb : ∀ᵐ w ∂P, |Y w| ≤ b) : MemLp Y 2 P :=
  MemLp.of_bound hm.aestronglyMeasurable b (by simpa only [Real.norm_eq_abs] using hb)

theorem bernstein_moment :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (Y : Ω → ℝ) (b v t : ℝ), AEMeasurable Y P →
    (∀ᵐ w ∂P, |Y w| ≤ b) → P[Y] = 0 → (∫ w, Y w ^ 2 ∂P) ≤ v →
    0 ≤ t → t*b < 3 →
    mgf Y P t ≤ Real.exp (t^2 / (2*(1-t*b/3)) * v) := by
  intro Ω _ P _ Y b v t hm hb he hv ht hr
  let c := t^2 / (2*(1-t*b/3))
  have hc : 0 ≤ c := div_nonneg (sq_nonneg _) (by linarith)
  have h2 := bounded_square P Y b hm hb
  have h1 := h2.integrable (by norm_num)
  have hi := integrable_exp_mul_of_le t b ht hm
    (hb.mono fun w hw => (le_abs_self _).trans hw)
  have hj : Integrable (fun w => 1 + t * Y w) P := (integrable_const (1:ℝ)).add (h1.const_mul t)
  have hk := h2.integrable_sq.const_mul c
  have h : (fun w => Real.exp (t*Y w)) ≤ᵐ[P]
      (fun w => 1 + t*Y w + c*(Y w)^2) := by
    filter_upwards [hb] with w hw
    have hh : |t*Y w| ≤ t*b := by
      rw [abs_mul,abs_of_nonneg ht]
      exact mul_le_mul_of_nonneg_left hw ht
    refine (third_remainder _ _ hh hr).trans ?_
    unfold c
    exact le_of_eq (by ring)
  refine (integral_mono_ae hi (hj.add hk) h).trans ?_
  change (∫ w, 1 + t*Y w + c*(Y w)^2 ∂P) ≤ _
  rw [integral_add hj hk,integral_add (integrable_const _) (h1.const_mul t),
    integral_const_mul,integral_const_mul,he,integral_const,probReal_univ,one_smul,
    mul_zero,add_zero,add_comm]
  exact (add_le_add_left (mul_le_mul_of_nonneg_left hv hc) 1).trans (Real.add_one_le_exp _)

end BanditRLProof.RL.ScalarConcentration
