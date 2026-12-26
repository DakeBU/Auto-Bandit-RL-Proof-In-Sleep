import BanditRLProof.RL.UniformApproximation

/-!
Agarwal et al., June 27, 2026. Assumption 8.5, p. 99. Every nonnegative upper rate is valid
for identically zero losses, including the zero function itself.
-/

open MeasureTheory

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem exact_uniform_rate :
  ∀ {G Z : Type*} [MeasurableSpace Z] (H : ℕ) (L : ℕ → G → Z → ℝ)
    (rate : ℕ → ℝ → ℝ),
    (∀ h < H, ∀ g z, L h g z = 0) →
    (∀ m > 0, ∀ p : ℝ, 0 < p → p < 1 → 0 ≤ rate m p) →
    uniformRate H L rate := by
  intro G Z _ H L rate hL hr m p hm hp hp' h hh ν hν
  have he (g) : L h g = fun _ => 0 := funext (hL h hh g)
  refine ⟨fun g => by rw [he]; exact integrable_zero _ _ _,Set.univ,
    MeasurableSet.univ,?_,?_⟩
  · rw [measure_univ]
    exact ENNReal.ofReal_le_one.mpr (sub_le_self _ hp.le)
  · intro D _ g
    rw [he]
    simpa [batchMean] using hr m hm p hp hp'

end BanditRLProof.RL.BellmanRank
