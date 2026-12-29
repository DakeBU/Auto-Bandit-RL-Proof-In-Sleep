import BanditRLProof.RL.UniformMatch

open MeasureTheory
open scoped ENNReal
open BanditRLProof.RL.BellmanRank

namespace Tests.UniformMatchCanary

theorem one_action (c : ℝ≥0∞) :
    (∫⁻ a, matchMass () a * c ∂uniformActions Unit) = c :=
  (uniform_match ()).2.2 (fun _ => c)

theorem extended_test :
    (∫⁻ a, matchMass false a * (if a then 0 else ∞) ∂uniformActions Bool) = ∞ :=
  (uniform_match false).2.2 (fun a => if a then 0 else ∞)

end Tests.UniformMatchCanary
