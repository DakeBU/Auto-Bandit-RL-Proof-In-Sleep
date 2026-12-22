import BanditRLProof.RL.AverageResidual
import Mathlib.Tactic.Ring

/-!
Agarwal et al., June 27, 2026. Propositions 8.3 and 8.4, pp. 97–98. Bounded candidate
scores guarantee integrability of every sampled residual.
-/

open MeasureTheory BanditRLProof.StageControl

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem prediction_size {S A : Type*} [MeasurableSpace S] [MeasurableSpace A]
    [Nonempty A] {H : ℕ} {q : ℕ → S × A → ℝ} {ρ : ℕ → S → A} {B : ℝ}
    (hc : consistent H q ρ) (hb : ∀ i < H, ∀ x, |q i x| ≤ B) (hz : 0 ≤ B)
    (h : ℕ) (s : S) : |predicted H q h s| ≤ B := by
  by_cases hh : h < H
  · rw [predicted_greedy hc h hh]
    exact hb h hh _
  · simpa [predicted,hh] using hz

theorem loss_integrable :
  ∀ {S A : Type*} [MeasurableSpace S] [MeasurableSpace A] [Nonempty A]
    (M : Model S A) (H h : ℕ), h < H →
    ∀ (q : ℕ → S × A → ℝ) (ρ : ℕ → S → A) (B : ℝ),
    consistent H q ρ → (∀ i < H, ∀ x, |q i x| ≤ B) →
    (∀ x y, |residual M H h q x y| ≤ 2*B+1) ∧
    (∀ ν : Measure ((S × A) × S), IsProbabilityMeasure ν →
      Integrable (Function.uncurry (residual M H h q)) ν) := by
  intro S A _ _ _ M H h hh q ρ B hc hb
  have ha (x : S × A) (y : S) : |residual M H h q x y| ≤ 2*B+1 := by
    have hq := hb h hh x
    have hv := prediction_size hc hb ((abs_nonneg _).trans hq) (h+1) y
    have hr : |M.r h x| ≤ 1 := by rw [abs_of_nonneg (M.bounds h x).1];exact (M.bounds h x).2
    unfold residual
    exact (abs_sub _ _).trans ((add_le_add ((abs_sub _ _).trans
      (add_le_add hq hr)) hv).trans_eq (by ring))
  refine ⟨ha,?_⟩
  intro ν hν
  have hm : Measurable (Function.uncurry (residual M H h q)) :=
    (((hc.2 h hh).1.sub (M.meas h)).comp measurable_fst).sub
      ((predicted_measurable hc (h+1)).comp measurable_snd)
  exact Integrable.of_bound hm.aestronglyMeasurable (2*B+1)
    (Filter.Eventually.of_forall fun z => by rw [Real.norm_eq_abs]; exact ha z.1 z.2)

end BanditRLProof.RL.BellmanRank
