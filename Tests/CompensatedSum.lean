import BanditRLProof.RL.CompensatedSum
import BanditRLProof.RL.FreedmanCounter

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.CompensatedSumCanary

theorem four_accumulated :
    ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)),
      let X := fun (_ : ℕ) => fourStep
      let S := fun w => ∑ i ∈ Finset.range 1, X i w
      let V := fun w => ∑ i ∈ Finset.range 1, fourLaw[fun a => X i a ^ 2 | F i] w
      (∫ w, Real.exp (1*S w-1^2/(2*(1-1*1/3))*V w) ∂fourLaw) ≤ 1 := by
  obtain ⟨F,_,hp,hm,hi,ha,h0,_⟩ := four_comparison
  letI : IsProbabilityMeasure fourLaw := hp
  exact ⟨F,(compensated_moment fourLaw F 1 (fun _ => fourStep) 1 one_pos.le
    (by simpa using hm) (by simpa using And.intro hi h0)
    (by simpa using ha) 1 one_pos.le (by norm_num)).2⟩

theorem zero_cap_markov {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (S V : Ω → ℝ)
    (hi : Integrable (fun w => Real.exp (1*S w-1*V w)) P)
    (hm : (∫ w, Real.exp (1*S w-1*V w) ∂P) ≤ 1) :
    P.real {w | 1 ≤ S w ∧ V w ≤ 0} ≤ Real.exp (-1) := by
  simpa using joint_exponential P S V 1 0 1 1 one_pos.le one_pos.le hi hm

end Tests.CompensatedSumCanary
