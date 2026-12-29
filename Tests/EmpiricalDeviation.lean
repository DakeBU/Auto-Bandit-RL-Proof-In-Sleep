import BanditRLProof.RL.EmpiricalDeviation

open MeasureTheory BanditRLProof.DiscountedRL
namespace Tests.BitCanary

theorem two_failures :
    bitSample.real {ω | deviationTwo ω ≤ bitRadius} < 1 - bitRisk ∧
    bitSample.real {ω | deviationOne ω ≤ Real.sqrt 2 * bitRadius} < 1 - bitRisk :=
  bit_results.2.2.2.2.2.2

theorem both_distances :
    deviationTwo (fun _ => true) = (Real.sqrt 2)⁻¹ ∧
    deviationOne (fun _ => true) = 1 := by
  norm_num [deviationTwo,deviationOne,fraction,Fintype.sum_bool]

end Tests.BitCanary
