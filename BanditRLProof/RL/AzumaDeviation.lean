import BanditRLProof.RL.FilteredProxy
import BanditRLProof.RL.ProxyTails

/-!
Agarwal et al., June 27, 2026. Theorem A.5 on p. 190. An increment with index i is
observed at i+1 and its conditional bound uses the information at i.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.Concentration
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem proxy_closed {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (v : ℝ≥0) (h : HasSubgaussianMGF Y v P)
    (e : ℝ) (he : 0 < e) :
    let z := if (v:ℝ) = 0 then (0:ℝ) else Real.exp (-(e^2)/(2*(v:ℝ)))
    P.real {w | e ≤ Y w} ≤ z ∧ P.real {w | e ≤ -Y w} ≤ z ∧
      P.real {w | e ≤ |Y w|} ≤ 2*z := by
  intro z
  have hb := proxy_tails P Y v h e he
  rcases eq_or_lt_of_le (zero_le v) with hv|hv
  · have h0 := (hb.2 hv.symm).le
    rw [show z = 0 by simp [z,← hv],mul_zero]
    refine ⟨(measureReal_mono ?_).trans h0,(measureReal_mono ?_).trans h0,h0⟩
    · exact fun w hw => le_trans (show e ≤ Y w from hw) (le_abs_self _)
    · exact fun w hw => le_trans (show e ≤ -Y w from hw) (neg_le_abs _)
  · have hv' : (v:ℝ) ≠ 0 := by exact_mod_cast hv.ne'
    simpa only [z,if_neg hv'] using hb.1 hv

theorem azuma_tails :
  ∀ {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ) (s : ℕ → ℝ≥0),
    (∀ i < n, Measurable[F (i+1)] (X i)) →
    (∀ i < n, Integrable (X i) P ∧ P[X i | F i] =ᵐ[P] (fun _ => 0)) →
    (∀ i < n, ∀ t : ℝ, Integrable (fun w => Real.exp (t * X i w)) P) →
    (∀ i < n, ∀ t : ℝ, P[fun w => Real.exp (t * X i w) | F i] ≤ᵐ[P]
      (fun _ => Real.exp (t^2 * (s i:ℝ)^2 / 2))) →
    ∀ e : ℝ, 0 < e →
    let S := fun w => ∑ i ∈ Finset.range n, X i w
    let v := ∑ i ∈ Finset.range n, (s i:ℝ)^2
    let z := if v = 0 then (0:ℝ) else Real.exp (-(e^2)/(2*v))
    P.real {w | e ≤ S w} ≤ z ∧ P.real {w | e ≤ -S w} ≤ z ∧
      P.real {w | e ≤ |S w|} ≤ 2*z := by
  intro Ω _ P _ F n X s hx _ hi hc e he
  have h := filtered_proxy P F n X s hx hi hc
  simpa only [NNReal.coe_sum,NNReal.coe_pow] using proxy_closed P _ _ h e he

end BanditRLProof.RL.ScalarConcentration
