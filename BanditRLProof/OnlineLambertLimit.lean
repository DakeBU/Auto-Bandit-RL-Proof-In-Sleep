import BanditRLProof.OnlineLambertIdentities
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
Orabona, arXiv 1912.13213v10, Theorem A.4, p. 291. The nonnegative branch is asymptotic to the natural
logarithm at infinity. The source gives the statement without proof.
-/

open Filter
open scoped NNReal

noncomputable section

namespace BanditRL.OnlineConvex

theorem lambert_unbounded :
    Tendsto (fun x : ℝ≥0 => (lambertW x : ℝ)) atTop atTop := by
  have ht : Tendsto (fun x : ℝ≥0 => (x:ℝ)) atTop atTop :=
    NNReal.tendsto_coe_atTop.mpr tendsto_id
  refine tendsto_atTop.2 fun b => ?_
  filter_upwards [ht.eventually (eventually_gt_atTop (b * Real.exp b))] with x hx
  by_contra! h
  have hw := (lambertW_spec x).1
  have hup := mul_le_mul h.le (Real.exp_le_exp.mpr h.le) (Real.exp_pos _).le
    ((lambertW x).property.trans h.le)
  exact hx.not_ge (hw ▸ hup)

theorem lambert_limit :
  Tendsto (fun x : ℝ≥0 => (lambertW x : ℝ) / Real.log x) atTop (nhds 1) := by
  have ht : Tendsto (fun x : ℝ≥0 => Real.log (lambertW x) / (lambertW x:ℝ)) atTop (nhds 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp lambert_unbounded
  have hi : Tendsto (fun x : ℝ≥0 => (1 + Real.log (lambertW x) / (lambertW x:ℝ))⁻¹)
      atTop (nhds 1) := by
    simpa using (ht.const_add (1:ℝ)).inv₀ (by norm_num)
  apply hi.congr'
  filter_upwards [eventually_gt_atTop (0:ℝ≥0)] with x hx
  obtain ⟨hw,_,_,he⟩ := lambert_identities x hx
  rw [he,← div_self hw.ne',← add_div,inv_div]

end BanditRL.OnlineConvex
