import BanditRLProof.RL.CompleteRank

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace
open BanditRLProof.RL.BellmanRank

namespace Tests.CompleteRankCanary

theorem product_class {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (hr : 0 ≤ R) (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M H φ R T) :
    let D := {v : EuclideanSpace ℝ (Fin d) // ‖v‖ ≤ R ∧
      ∀ x, |table (fun y => (φ y).ofLp) v.ofLp x| ≤ (H:ℝ)}
    let w := fun (g : Fin H → D) (h : ℕ) => if hh : h < H then (g ⟨h,hh⟩).val else 0
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    ∀ π : (Fin H → D) → ℕ → S → A, (∀ g, consistent H (Q g) (π g)) →
      qRank M μ H d Q π := by
  intro D w Q π hc
  have h0 (g) : w g H = 0 := by simp [w]
  have hw (g h) (hh : h < H) : ‖w g h‖ ≤ R := by
    simp only [w,dif_pos hh]
    exact (g ⟨h,hh⟩).property.1
  have hq (g h) (hh : h < H) (x) : |Q g h x| ≤ (H:ℝ) := by
    simp only [Q,w,dif_pos hh]
    exact (g ⟨h,hh⟩).property.2 x
  exact (complete_rank M μ H d φ R T w π hr hm hb ht h0 hw hq hc).1

theorem last_weight {S A F : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {d : ℕ} (M : Model S A) (μ : Measure S) [IsProbabilityMeasure μ]
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (w : F → ℕ → EuclideanSpace ℝ (Fin d)) (π : F → ℕ → S → A)
    (hr : 0 ≤ R) (hm : Measurable φ) (hb : ∀ x, ‖φ x‖ ≤ 1) (ht : boundedBackups M 1 φ R T)
    (h0 : ∀ g, w g 1 = 0) (hw : ∀ g, ‖w g 0‖ ≤ R) :
    let Q := fun g h => table (fun y => (φ y).ofLp) (w g h).ofLp
    (∀ g x, |Q g 0 x| ≤ 1) → (∀ g, consistent 1 (Q g) (π g)) →
    ∀ f g, qError M μ 1 0 (π f) (Q g) =
      ⟪∫ x, φ x ∂pairLaw M μ (π f) 0,w g 0 - T 0 0⟫ := by
  intro Q hq hc f g
  have hf := (complete_rank M μ 1 d φ R T w π hr hm hb ht h0
    (by simpa using hw) (by simpa [Q] using hq) hc).2 0 Nat.one_pos
  simpa only [Nat.zero_add,h0] using hf.2.2.2.2 f g

end Tests.CompleteRankCanary
