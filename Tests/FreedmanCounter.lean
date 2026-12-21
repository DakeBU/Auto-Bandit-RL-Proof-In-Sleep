import BanditRLProof.RL.FreedmanCounter

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.FreedmanCounterCanary

theorem half_failure :
    ∃ F : Filtration ℕ (inferInstance : MeasurableSpace (Fin 4)),
      fourLaw.real {w | Real.exp (-1/(2*(fourLaw[fun a => (fourStep a)^2 | F 0] w + 1/3))) <
        fourLaw.real {a | 1 ≤ fourStep a}} = 1/2 := by
  obtain ⟨F,_,_,_,_,_,_,_,h⟩ := four_comparison
  exact ⟨F,h⟩

theorem inactive_atom : fourLaw.real {w | fourInfo w = 0} = 1/2 := by
  rw [four_event]
  norm_num [Set.indicator,fourInfo,fourStep,show (2:Fin 4) ≠ 0 by decide,
    show (2:Fin 4) ≠ 1 by decide,show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide]

end Tests.FreedmanCounterCanary
