import BanditRLProof.RL.FreedmanBound

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.FreedmanBoundCanary

theorem cap_zero :
    ∃ t : ℝ, 0 ≤ t ∧ t*1 < 3 ∧
      -t*1+t^2/(2*(1-t*1/3))*0 = -(1^2)/(2*(0+1*1/3)) :=
  variance_choice 1 1 0 one_pos.le one_pos le_rfl (by norm_num)

theorem vanishing_bound {Ω : Type*} [mΩ : MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (F : Filtration ℕ mΩ) (n : ℕ) (X : ℕ → Ω → ℝ)
    (hx : ∀ i < n, Measurable[F (i+1)] (X i))
    (hh : ∀ i < n, Integrable (X i) P ∧ P[X i | F i] =ᵐ[P] (fun _ => 0))
    (ha : ∀ i < n, ∀ᵐ w ∂P, |X i w| ≤ 0)
    (hv : ∀ᵐ w ∂P, (∑ i ∈ Finset.range n, P[fun a => X i a ^ 2 | F i] w) ≤ 0) :
    P.real {w | 1 ≤ ∑ i ∈ Finset.range n, X i w} = 0 := by
  apply le_antisymm _ measureReal_nonneg
  simpa using (freedman_bound P F n X 0 le_rfl hx hh ha 1 0 one_pos le_rfl).2 hv

end Tests.FreedmanBoundCanary
