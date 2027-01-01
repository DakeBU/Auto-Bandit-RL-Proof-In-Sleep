import BanditRLProof.RL.LinearApproximation

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.LinearApproximationCanary

theorem product_class {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hr : 0 ≤ R) (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M H φ R T) :
    let D := {v : EuclideanSpace ℝ (Fin d) // ‖v‖ ≤ R ∧
      ∀ x, |table (fun y => (φ y).ofLp) v.ofLp x| ≤ (H:ℝ)}
    let w := fun (g : Fin H → D) (h : ℕ) => if hh : h < H then (g ⟨h,hh⟩).val else 0
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    uniformRate H (scoreFamily M H Q) (fun m p => qRadius d m R H p) := by
  intro D w Q
  have h0 (g) : w g H = 0 := by simp [w]
  have hw (g h) (hh : h < H) : ‖w g h‖ ≤ R := by
    simp only [w,dif_pos hh]
    exact (g ⟨h,hh⟩).property.1
  have hq (g h) (hh : h < H) (x) : |Q g h x| ≤ (H:ℝ) := by
    simp only [Q,w,dif_pos hh]
    exact (g ⟨h,hh⟩).property.2 x
  exact linear_approximation M H d φ R T w hr hm hb ht h0 hw hq

theorem no_dates (M : Model Unit Unit) (φ : Unit × Unit → EuclideanSpace ℝ (Fin 1))
    (T : ℕ → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
    (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M 0 φ 0 T) :
    let Q := fun (_ : Unit) (_ : ℕ) =>
      table (fun y => (φ y).ofLp) (0 : EuclideanSpace ℝ (Fin 1)).ofLp
    uniformRate 0 (scoreFamily M 0 Q) (fun m p => qRadius 1 m 0 (0:ℕ) p) :=
  linear_approximation M 0 1 φ 0 T (fun (_ : Unit) _ => 0) le_rfl
    (measurable_of_finite _) hb ht (by simp) (by simp) (by simp)

end Tests.LinearApproximationCanary
