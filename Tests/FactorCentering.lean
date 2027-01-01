import BanditRLProof.RL.FactorCentering

open MeasureTheory
open scoped RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.FactorCenteringCanary

theorem double_attained :
    ∃ X W : Bool → EuclideanSpace ℝ (Fin 1),
      factors (fun _ _ => 0) X W 1 1 ∧
      factors (fun _ _ => 0) X (recenter W true) 1 2 ∧
      ‖recenter W true false‖ = 2 := by
  let w : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
  have hw : ‖w‖ = 1 := by simp [w]
  let W := fun b : Bool => if b then w else -w
  let X := fun _ : Bool => (0 : EuclideanSpace ℝ (Fin 1))
  have hf : factors (fun _ _ => 0) X W 1 1 := by
    refine ⟨le_rfl,le_rfl,by simp [X],?_,by simp [X]⟩
    intro b
    cases b <;> simp [W,hw]
  refine ⟨X,W,hf,?_,?_⟩
  · simpa using (shift_factors true hf (fun _ => rfl)).2
  · change ‖-w-w‖ = 2
    rw [sub_eq_add_neg,← neg_add, norm_neg,← two_smul ℝ w,norm_smul,hw]
    norm_num

theorem empty_horizon {F : Type*} (z : F) (d : ℕ) (E : ℕ → F → F → ℝ) :
    centeredBound 0 d E z :=
  center_rank 0 d E z (fun h hh => (Nat.not_lt_zero h hh).elim)
    (fun h hh => (Nat.not_lt_zero h hh).elim)

end Tests.FactorCenteringCanary
