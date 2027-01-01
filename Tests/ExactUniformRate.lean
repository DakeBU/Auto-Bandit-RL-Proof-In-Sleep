import BanditRLProof.RL.ExactUniformRate

open MeasureTheory
open BanditRLProof.RL.BellmanRank

namespace Tests.ExactUniformRateCanary

theorem zero_rate :
    uniformRate 2 (fun (_ : ℕ) (_ : Bool) (_ : Unit) => (0:ℝ)) (fun _ _ => 0) :=
  exact_uniform_rate _ _ _ (fun _ _ _ _ => rfl) (fun _ _ _ _ _ => le_rfl)

theorem arbitrary_slack :
    uniformRate 1 (fun (_ : ℕ) (_ : ℕ) (_ : Unit) => (0:ℝ)) (fun m p => (m:ℝ)+p) :=
  exact_uniform_rate _ _ _ (fun _ _ _ _ => rfl) (by intro m hm p hp _; positivity)

end Tests.ExactUniformRateCanary
