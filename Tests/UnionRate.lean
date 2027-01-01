import BanditRLProof.RL.UnionRate

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformLoss

namespace Tests.UnionRateCanary

theorem two_features (ν : Measure (Bool × Unit × Bool)) [IsProbabilityMeasure ν] :
    let φ := fun (_ : Bool) (_ : Bool) (_ : Unit) => (0 : EuclideanSpace ℝ (Fin 0))
    let r := fun (s : Bool) (_ : Unit) => if s then (1:ℝ) else 0
    let C := fun i => weights (φ i) 0 1
    ∃ E : Set (Fin 1 → Bool × Unit × Bool), MeasurableSet E ∧
      ENNReal.ofReal (1-1/2) ≤ Measure.pi (fun _ : Fin 1 => ν) E ∧
      ∀ D ∈ E, (⨆ i, ⨆ u : ↥(C i), ⨆ v : ↥(C i),
        deviation ν (qLoss (φ i) r u.val v.val) D) ≤ 15 * qScale 0 1 0 1 (1/4) := by
  intro φ r C
  have h := union_rate φ r ν 0 1 (1/2) 1 le_rfl le_rfl (by norm_num) (by norm_num) (by norm_num)
    one_pos (by simp [φ]) (by intro s a;cases s <;> simp [r])
    (fun _ _ _ _ _ => measurable_of_finite _)
  rw [show (1:ℝ)/2 / Fintype.card Bool = 1/4 by norm_num] at h
  exact h

theorem two_allow_any (p : ℝ) (hp : p < 1) : 2*p ≤ (Fintype.card Bool:ℝ) := by
  norm_num
  linarith

end Tests.UnionRateCanary
