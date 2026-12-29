import BanditRLProof.RL.QUniform

open MeasureTheory ProbabilityTheory Set Metric Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.Covering
open BanditRLProof.RL.UniformLoss

namespace Tests.QUniformCanary

theorem allowance_at_one : 2 ≤ qRadius 1 1 (1/1000) 1 (99/100) := by
  unfold qRadius
  have h : (2:ℝ)/(1:ℕ) = 2 := by norm_num
  rw [h]
  exact le_add_of_nonneg_left (by positivity)

theorem empty_coordinates (ν : Measure (Bool × Unit × Bool)) [IsProbabilityMeasure ν] :
    let φ := fun (_ : Bool) (_ : Unit) => (0 : EuclideanSpace ℝ (Fin 0))
    let r := fun (s : Bool) (_ : Unit) => if s then (1:ℝ) else 0
    let C := weights φ 0 1
    ∃ E : Set (Fin 1 → Bool × Unit × Bool), MeasurableSet E ∧
      ENNReal.ofReal (1-1/2) ≤ Measure.pi (fun _ : Fin 1 => ν) E ∧
      ∀ D ∈ E, (⨆ u : ↥C, ⨆ v : ↥C, deviation ν (qLoss φ r u.val v.val) D) ≤
        qRadius 0 1 0 1 (1/2) := by
  intro φ r C
  exact q_uniform φ r ν 0 1 (1/2) 1 le_rfl le_rfl (by norm_num) (by norm_num)
    one_pos (by simp [φ]) (by intro s a;cases s <;> simp [r])
    (fun _ _ _ _ => measurable_of_finite _)

end Tests.QUniformCanary
