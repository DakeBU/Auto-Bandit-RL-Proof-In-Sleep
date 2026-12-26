import BanditRLProof.RL.OccupancyCoordinates

open MeasureTheory
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.OccupancyCoordinatesCanary

theorem discard_unused :
    let β := fun n : ℕ => (WithLp.toLp 2 ![(1:ℝ),n] : EuclideanSpace ℝ (Fin 2))
    let ψ := fun _ : Unit => (WithLp.toLp 2 ![(1:ℝ),0] : EuclideanSpace ℝ (Fin 2))
    representsLaw (fun _ => Measure.dirac ()) β ψ ∧
      ∃ (u : ℕ → EuclideanSpace ℝ (Fin 2)) (B : ℝ),
        1 ≤ B ∧ (∀ f, ‖u f‖ ≤ B) ∧ representsLaw (fun _ => Measure.dirac ()) u ψ := by
  intro β ψ
  have hr : representsLaw (fun _ => Measure.dirac ()) β ψ := by
    intro f x
    cases x
    change (Measure.dirac ()).real {()} = (ψ ()).ofLp ⬝ᵥ star (β f).ofLp
    rw [show ({()} : Set Unit) = Set.univ from Set.eq_univ_of_forall
      (fun _ => Set.mem_singleton_iff.mpr (Subsingleton.elim _ _)),probReal_univ]
    simp [β,ψ,dotProduct,Fin.sum_univ_two]
  exact ⟨hr,occupancy_coordinates _ β ψ (fun _ => inferInstance) hr⟩

theorem unbounded_raw (b : ℝ) :
    ∃ n : ℕ, b < ‖(WithLp.toLp 2 ![(1:ℝ),n] : EuclideanSpace ℝ (Fin 2))‖ := by
  obtain ⟨n,hn⟩ := exists_nat_gt b
  refine ⟨n,hn.trans_le ?_⟩
  let u : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![(1:ℝ),n]
  simpa [u] using (PiLp.norm_apply_le u (1 : Fin 2))

end Tests.OccupancyCoordinatesCanary
