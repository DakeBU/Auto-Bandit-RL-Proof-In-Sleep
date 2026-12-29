import BanditRLProof.RL.OccupancyColumns

open MeasureTheory
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.OccupancyColumnsCanary

theorem signed_column (n : ℕ) :
    let u : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ => 1)
    (∫ _x, -(n:ℝ) ∂Measure.dirac ()) = ⟪u,∑ _x : Unit, (-(n:ℝ)) • u⟫ := by
  intro u
  have hr : representsLaw (fun _ : ℕ => Measure.dirac ()) (fun _ => u) (fun _ => u) := by
    intro _ x
    cases x
    change (Measure.dirac ()).real {()} = u.ofLp ⬝ᵥ star u.ofLp
    rw [show ({()} : Set Unit) = Set.univ from Set.eq_univ_of_forall
      (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)),probReal_univ]
    simp [u,dotProduct]
  exact occupancy_sum (fun _ : ℕ => Measure.dirac ()) (fun _ => u) (fun _ => u)
    (fun g _ => -(g:ℝ)) (fun _ => inferInstance) hr 0 n

theorem absolute_budget (ψ : Bool → EuclideanSpace ℝ (Fin 2)) :
    max 1 (∑ i, (2:ℝ) * ‖ψ i‖) = max 1 (2*‖ψ false‖ + 2*‖ψ true‖) := by
  simp [add_comm]

end Tests.OccupancyColumnsCanary
