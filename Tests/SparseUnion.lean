import BanditRLProof.RL.SparseUnion

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.SparseUnionCanary

theorem one_subset_high_failure (ν : Measure (Bool × Unit × Bool)) [IsProbabilityMeasure ν] :
    let φ := fun (_ : ↥(choices 1 1)) (_ : Bool) (_ : Unit) => (0 : EuclideanSpace ℝ (Fin 1))
    let r := fun (s : Bool) (_ : Unit) => if s then (1:ℝ) else 0
    let C := fun i => weights (φ i) 0 1
    ∃ E : Set (Fin 1 → Bool × Unit × Bool), MeasurableSet E ∧
      ENNReal.ofReal (1-99/100) ≤ Measure.pi (fun _ : Fin 1 => ν) E ∧
      ∀ X ∈ E, (⨆ i, ⨆ u : ↥(C i), ⨆ v : ↥(C i),
        deviation ν (qLoss (φ i) r u.val v.val) X) ≤ sparseRadius 1 1 1 0 1 (99/100) := by
  intro φ r C
  exact sparse_union φ r ν 0 1 (99/100) 1 one_pos le_rfl le_rfl le_rfl (by norm_num)
    (by norm_num) one_pos (by simp [φ]) (by intro s a;cases s <;> simp [r])
    (fun _ _ _ _ _ => measurable_of_finite _)

theorem residual_term : 2 ≤ sparseRadius 4 2 1 0 1 (1/2) := by
  unfold sparseRadius
  have h : (2:ℝ)/(1:ℕ) = 2 := by norm_num
  rw [h]
  exact le_add_of_nonneg_left (by positivity)

end Tests.SparseUnionCanary
