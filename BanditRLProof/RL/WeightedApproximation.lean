import BanditRLProof.RL.ScoreApproximation

/-!
Agarwal et al., June 27, 2026. Equation (8.3) and Corollary 8.7, pp. 99–100. Only the
weighted loss incurs a factor equal to the number of actions.
-/

open MeasureTheory ProbabilityTheory BanditRLProof.StageControl
open scoped ProbabilityTheory ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

/-- Candidate-indexed inverse propensity loss retaining the terminal convention. -/
def weightedFamily {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Fintype A] (M : Model S A) (H : ℕ) (q : G → ℕ → S × A → ℝ)
    (ρ : G → ℕ → S → A) (h : ℕ) (g : G) : (S × A) × S → ℝ :=
  importanceLoss M H h (ρ g) (q g)

theorem weighted_bound {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [MeasurableSingletonClass A] [Fintype A] [Nonempty A]
    (M : Model S A) {H : ℕ} {q : G → ℕ → S × A → ℝ} {ρ : G → ℕ → S → A}
    (hc : ∀ g, consistent H (q g) (ρ g)) (hb : ∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ))
    (h : ℕ) (hh : h < H) (g : G) (z : (S × A) × S) :
    |weightedFamily M H q ρ h g z| ≤ 3*Fintype.card A*H := by
  rcases z with ⟨⟨s,a⟩,y⟩
  unfold weightedFamily
  rw [(importance_formula M H h hh (ρ g) (q g) (hc g)).2]
  by_cases ha : a = ρ g h s
  · rw [Set.indicator_of_mem (Set.mem_singleton_iff.mpr ha),one_div,one_div,inv_inv,
      abs_mul,abs_of_nonneg (Nat.cast_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (score_bound M hc hb h hh g ((s,a),y))
      (Nat.cast_nonneg _)).trans_eq (by ring)
  · rw [Set.indicator_of_notMem (by simpa using ha),zero_div,zero_mul,abs_zero]
    positivity

theorem weighted_approximation :
  ∀ {G S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [MeasurableSingletonClass A]
    [Fintype A] [Nonempty A] [Fintype G] [Nonempty G] (M : Model S A) (H : ℕ)
    (q : G → ℕ → S × A → ℝ) (ρ : G → ℕ → S → A),
    (∀ g, consistent H (q g) (ρ g)) → (∀ g h, h < H → ∀ x, |q g h x| ≤ (H:ℝ)) →
    uniformRate H (weightedFamily M H q ρ)
      (finiteRadius (3*Fintype.card A*H) (Fintype.card G)) := by
  intro G S A _ _ _ _ _ _ _ M H q ρ hc hb
  apply bounded_class H _ _ (by positivity)
  intro h hh g
  exact ⟨(importance_formula M H h hh (ρ g) (q g) (hc g)).1,weighted_bound M hc hb h hh g⟩

end BanditRLProof.RL.BellmanRank
