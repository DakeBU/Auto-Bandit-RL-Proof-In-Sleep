import BanditRLProof.RL.FiniteApproximation
import Mathlib.Tactic.FieldSimp

/-!
Agarwal et al., June 27, 2026. Corollary 8.7, p. 100. Apply the rate at one over the
number of round and stage pairs times the total failure budget.
-/

open MeasureTheory
open scoped ENNReal

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem allocated_radius (B : ℝ) (n H T m : ℕ) (δ : ℝ)
    (hH : 0 < H) (hT : 0 < T) (hd : 0 < δ) (hd' : δ < 1) :
    let p := δ / (T * (H:ℝ))
    0 < p ∧ p < 1 ∧ finiteRadius B n m p =
      B * Real.sqrt (2 * Real.log (2 * n * T * (H:ℝ) / δ) / m) := by
  intro p
  have ht : 1 ≤ T * (H:ℝ) := by
    exact_mod_cast Nat.mul_pos hT hH
  have hden : 0 < T * (H:ℝ) := zero_lt_one.trans_le ht
  refine ⟨div_pos hd hden,(div_lt_one hden).mpr (hd'.trans_le ht),?_⟩
  unfold finiteRadius p
  rw [div_div_eq_mul_div,← mul_assoc]

theorem allocated_error :
  ∀ {G Z : Type*} [MeasurableSpace Z] [Fintype G] (H : ℕ)
    (L : ℕ → G → Z → ℝ) (B : ℝ) (T m : ℕ) (δ : ℝ),
    uniformRate H L (finiteRadius B (Fintype.card G)) →
    0 < H → 0 < T → 0 < m → 0 < δ → δ < 1 →
    ∀ h < H, ∀ (ν : Measure Z) [IsProbabilityMeasure ν],
    uniformEvent ν (L h) m (δ / (T * (H:ℝ)))
      (B * Real.sqrt (2 * Real.log (2 * Fintype.card G * T * (H:ℝ) / δ) / m)) := by
  intro G Z _ _ H L B T m δ hr hH hT hm hd hd' h hh ν hν
  obtain ⟨hp,hp',he⟩ := allocated_radius B (Fintype.card G) H T m δ hH hT hd hd'
  rw [← he]
  exact hr m _ hm hp hp' h hh ν

end BanditRLProof.RL.BellmanRank
