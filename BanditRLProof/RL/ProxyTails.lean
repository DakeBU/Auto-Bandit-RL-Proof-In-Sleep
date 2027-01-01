import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Positivity

/-!
Agarwal et al., June 27, 2026. Theorem A.3 on p. 189. Include both directions for a positive
scale and the vanishing deviation probability at scale zero.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal ProbabilityTheory

noncomputable section

namespace BanditRLProof.RL.ScalarConcentration

theorem proxy_tails {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Ω → ℝ) (v : ℝ≥0) (h : HasSubgaussianMGF Y v P)
    (e : ℝ) (he : 0 < e) :
    let z := Real.exp (-(e^2)/(2*(v:ℝ)))
    (0 < v → P.real {w | e ≤ Y w} ≤ z ∧ P.real {w | e ≤ -Y w} ≤ z ∧
      P.real {w | e ≤ |Y w|} ≤ 2*z) ∧
    (v = 0 → P.real {w | e ≤ |Y w|} = 0) := by
  intro z
  constructor
  · intro _
    have hl : P.real {w | e ≤ Y w} ≤ z := h.measure_ge_le he.le
    have hr : P.real {w | e ≤ -Y w} ≤ z := h.neg.measure_ge_le he.le
    refine ⟨hl,hr,?_⟩
    have hs : {w | e ≤ |Y w|} ⊆ {w | e ≤ Y w} ∪ {w | e ≤ -Y w} := by
      intro w hw
      change e ≤ |Y w| at hw
      rw [abs_eq_max_neg,le_max_iff] at hw
      exact hw
    exact (measureReal_mono hs).trans ((measureReal_union_le _ _).trans
      ((add_le_add hl hr).trans (two_mul z).symm.le))
  · intro hv
    rw [hv] at h
    rw [measureReal_eq_zero_iff,measure_eq_zero_iff_ae_notMem]
    filter_upwards [h.ae_eq_zero_of_hasSubgaussianMGF_zero] with w hw
    simp [hw,he.not_ge]

theorem centered_deviation :
  ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (X : Ω → ℝ) (s : ℝ≥0), HasSubgaussianMGF (fun w => X w - P[X]) (s^2) P →
    ∀ e : ℝ, 0 < e →
    let z := Real.exp (-(e^2)/(2*(s:ℝ)^2))
    (0 < s → P.real {w | e ≤ X w - P[X]} ≤ z ∧
      P.real {w | e ≤ P[X] - X w} ≤ z ∧ P.real {w | e ≤ |X w - P[X]|} ≤ 2*z) ∧
    (s = 0 → P.real {w | e ≤ |X w - P[X]|} = 0) := by
  intro Ω _ P _ X s h e he z
  obtain ⟨hp,hz⟩ := proxy_tails P _ _ h e he
  constructor
  · intro hs
    simpa only [z,NNReal.coe_pow,neg_sub] using hp (pow_pos hs 2)
  · intro hs
    exact hz (by rw [hs];norm_num)

end BanditRLProof.RL.ScalarConcentration
