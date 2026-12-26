import BanditRLProof.RL.LinearEvent

open MeasureTheory BanditRLProof.RL.UniformLoss
open BanditRLProof.RL.BellmanRank

namespace Tests.LinearEventCanary

theorem zero_dimension (ν : Measure (Unit × Bool × Unit)) [IsProbabilityMeasure ν] :
    let φ := fun (_ : Unit) (_ : Bool) => (0 : EuclideanSpace ℝ (Fin 0))
    uniformEvent ν (fun _ : ℕ => qLoss φ (fun _ _ => 0) 0 0) 2 (1/2)
      (qRadius 0 2 0 1 (1/2)) := by
  intro φ
  refine linear_event φ (fun _ _ => 0) ν 0 1 (1/2) 2 (fun _ : ℕ => 0)
    (fun _ => 0) le_rfl le_rfl (by norm_num) (by norm_num) (by decide)
    (by simp [φ]) (by simp) (fun _ _ _ _ => measurable_of_finite _) ?_ ?_ <;>
      simp [weights]

theorem retained_error (d m : ℕ) (W H p : ℝ) (hh : 0 ≤ H) :
    2/(m:ℝ) ≤ qRadius d m W H p := by
  unfold qRadius
  exact le_add_of_nonneg_left (by positivity)

end Tests.LinearEventCanary
