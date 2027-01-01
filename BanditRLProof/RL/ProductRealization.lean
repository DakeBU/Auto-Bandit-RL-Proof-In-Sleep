import BanditRLProof.RL.BoundedOptimum
import BanditRLProof.RL.QStability

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101.
The full product over the active dates contains a single candidate
realizing all the optimal tables.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open BanditRLProof.RL.UniformLoss
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Read the candidate weight at an active date, using zero outside the horizon. -/
def productWeight {S A : Type*} {d : ℕ} (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (W : ℝ)
    (g : Fin H → ↥(weights (fun s a => φ (s,a)) W H))
    (h : ℕ) : EuclideanSpace ℝ (Fin d) :=
  if hh : h < H then (g ⟨h,hh⟩).val else 0

/-- The action scores from the full product of admissible stage weights. -/
def productScore {S A : Type*} {d : ℕ} (H : ℕ)
    (φ : S × A → EuclideanSpace ℝ (Fin d)) (W : ℝ)
    (g : Fin H → ↥(weights (fun s a => φ (s,a)) W H)) (h : ℕ) :=
  table (fun y => (φ y).ofLp) (productWeight H φ W g h).ofLp

theorem product_realization :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (W : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    0 ≤ W → boundedBackups M H φ W T →
    let w := productWeight H φ W
    let Q := productScore H φ W
    (∃ z, realizes M H (Q z)) ∧ (∀ g, w g H = 0) ∧
      (∀ g h, h < H → ‖w g h‖ ≤ W) ∧ (∀ g h, h < H → ∀ x, |Q g h x| ≤ (H:ℝ)) := by
  intro S A _ _ _ d M H φ W T hw hb w Q
  have he (h : Fin H) : ∃ u : ↥(weights (fun s a => φ (s,a)) W H),
      table (fun y => (φ y).ofLp) u.val.ofLp = atStage M H h := by
    obtain ⟨v,hv,hq,hr⟩ := bounded_optimum M H φ W T hw hb h h.isLt.le
    refine ⟨⟨v,hv,?_⟩,hq⟩
    intro s a
    change |table (fun y => (φ y).ofLp) v.ofLp (s,a)| ≤ (H:ℝ)
    rw [hq,abs_of_nonneg (hr _).1]
    exact (hr _).2.trans (Nat.cast_le.mpr (Nat.sub_le _ _))
  choose z hz using he
  refine ⟨⟨z,?_⟩,?_,?_,?_⟩
  · intro h hh
    simp only [Q,productScore,productWeight,dif_pos hh]
    exact hz ⟨h,hh⟩
  · intro g
    simp [w,productWeight]
  · intro g h hh
    simp only [w,productWeight,dif_pos hh]
    exact (g ⟨h,hh⟩).property.1
  · rintro g h hh ⟨s,a⟩
    simp only [Q,productScore,productWeight,dif_pos hh]
    exact (g ⟨h,hh⟩).property.2 s a

end BanditRLProof.RL.BellmanRank
