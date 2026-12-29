import BanditRLProof.RL.BernsteinSum

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.BernsteinSumCanary

theorem tilt_above_two :
    (2:ℝ) < (9/(1+1*9/3) : ℝ) ∧ 9/(1+1*9/3)*1 < (3:ℝ) := by
  exact ⟨by norm_num,(third_choice 2 1 1 9 (by norm_num) (by norm_num) (by norm_num)).2.1⟩

theorem three_centered {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Y : Fin 3 → Ω → ℝ) (hi : iIndepFun Y P)
    (hm : ∀ i, Measurable (Y i)) (ha : ∀ i, ∀ᵐ w ∂P, |Y i w| ≤ 2)
    (hz : ∀ i, P[Y i] = 0) (hv : ∀ i, (∫ w, Y i w ^ 2 ∂P) ≤ 1) :
    P.real {w | 1 ≤ (∑ i, Y i w)/3} ≤ Real.exp (-(3*1^2)/(2*1+(2/3)*2*1)) := by
  simpa using bernstein_sum P 3 (by decide) Y 2 1 (by norm_num) one_pos hi hm ha hz hv 1 one_pos

end Tests.BernsteinSumCanary
