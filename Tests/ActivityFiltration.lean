import BanditRLProof.RL.ActivityFiltration

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
open BanditRLProof.RL.ScalarConcentration

namespace Tests.ActivityFiltrationCanary

theorem mean_zero : (∫ w, fourStep w ∂fourLaw) = 0 := by
  rw [four_integral]
  norm_num [fourStep,show (2:Fin 4) ≠ 0 by decide,show (2:Fin 4) ≠ 1 by decide,
    show (3:Fin 4) ≠ 0 by decide,show (3:Fin 4) ≠ 1 by decide]

theorem same_information : fourInfo 0 = fourInfo 1 ∧ fourStep 0 ≠ fourStep 1 := by
  norm_num [fourInfo,fourStep]

end Tests.ActivityFiltrationCanary
