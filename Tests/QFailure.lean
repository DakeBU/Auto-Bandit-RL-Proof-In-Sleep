import BanditRLProof.RL.QFailure

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.QFailureCanary

theorem singleton_action {d : ℕ} (φ : Bool → Unit → EuclideanSpace ℝ (Fin d))
    (r : Bool → Unit → ℝ) (u v : EuclideanSpace ℝ (Fin d)) (s t : Bool) :
    qLoss φ r u v (s,(),t) =
      u.ofLp ⬝ᵥ (φ s ()).ofLp - r s () - v.ofLp ⬝ᵥ (φ t ()).ofLp := by
  simp [qLoss]

theorem both_outcomes (s : Bool) :
    let φ := fun (_ : Bool) (_ : Unit) => (0 : EuclideanSpace ℝ (Fin 1))
    let r := fun (s : Bool) (_ : Unit) => if s then (1:ℝ) else 0
    |qLoss φ r 0 0 (s,(),false) - (-(1/2))| = 1/2 := by
  cases s <;> norm_num [qLoss]

end Tests.QFailureCanary
