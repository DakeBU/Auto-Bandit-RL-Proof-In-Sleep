import BanditRLProof.RL.FeatureMeans

/-!
Agarwal et al., June 27, 2026. Proposition 8.4, p. 98. Connect the operator identity to
equation (3.1) on p. 37 and recover linear rewards at zero.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
open scoped ProbabilityTheory RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- All-weight Bellman identities for measurable attained envelopes and radius invariance. -/
def boundedBackups {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ w : EuclideanSpace ℝ (Fin d),
    let q := table (fun y => (φ y).ofLp) w.ofLp
    Measurable (envelope q) ∧ ∀ s, ∃ a, ∀ b, q (s,b) ≤ q (s,a)) ∧
  ∀ h < H, ∀ w : EuclideanSpace ℝ (Fin d),
    (∀ x, ⟪T h w,φ x⟫ = M.r h x +
      ∫ s, envelope (table (fun y => (φ y).ofLp) w.ofLp) s ∂M.P h x) ∧
    (‖w‖ ≤ R → ‖T h w‖ ≤ R)

theorem zero_table {S A : Type*} [Nonempty A] {d : ℕ}
    (φ : S × A → EuclideanSpace ℝ (Fin d)) :
    envelope (table (fun y => (φ y).ofLp) (0 : EuclideanSpace ℝ (Fin d)).ofLp) =
      fun _ => 0 := by
  funext s
  simp [envelope,table]

theorem complete_operator :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A] {d : ℕ}
    (M : Model S A) (H : ℕ) (φ : S × A → EuclideanSpace ℝ (Fin d)) (R : ℝ)
    (T : ℕ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)),
    (∀ x, ‖φ x‖ ≤ 1) → boundedBackups M H φ R T →
    closedBackups M H (fun y => (φ y).ofLp) ∧
    (∀ w : EuclideanSpace ℝ (Fin d), ∀ ν : Measure S, IsProbabilityMeasure ν →
      Integrable (envelope (table (fun y => (φ y).ofLp) w.ofLp)) ν) ∧
    ∀ h < H, ∀ x, ⟪T h 0,φ x⟫ = M.r h x := by
  intro S A _ _ _ d M H φ R T hb ht
  refine ⟨?_,?_,?_⟩
  · intro h hh w
    let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 w
    refine ⟨(T h u).ofLp,?_⟩
    intro x
    exact (table_inner φ (T h u) x).trans ((ht.2 h hh u).1 x)
  · intro w ν hp
    obtain ⟨hm,ha⟩ := ht.1 w
    refine Integrable.of_bound hm.aestronglyMeasurable ‖w‖ ?_
    refine Filter.Eventually.of_forall fun s => ?_
    obtain ⟨a,hu⟩ := ha s
    rw [Real.norm_eq_abs,envelope,ciSup_eq_of_forall_le_of_forall_lt_exists_gt hu
      (fun _ hlt => ⟨a,hlt⟩)]
    exact table_size φ hb w (s,a)
  · intro h hh x
    simpa only [zero_table,integral_zero,add_zero] using (ht.2 h hh 0).1 x

end BanditRLProof.RL.BellmanRank
