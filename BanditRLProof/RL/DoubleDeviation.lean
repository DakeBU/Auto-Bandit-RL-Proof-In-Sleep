import BanditRLProof.RL.DeviationSize

/-!
Agarwal et al., June 27, 2026. Corollary 8.8, p. 101. Uniform boundedness makes the double
supremum an upper bound on each individual deviation.
-/

open MeasureTheory BanditRLProof.RL.UniformLoss

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem double_deviation :
  ∀ {Z I J : Type*} [MeasurableSpace Z] (ν : Measure Z) [IsProbabilityMeasure ν]
    {m : ℕ} (D : Fin m → Z) (f : I → J → Z → ℝ) (B : ℝ),
    0 < m → 0 ≤ B → (∀ i j, Integrable (f i j) ν) → (∀ i j z, |f i j z| ≤ B) →
    ∀ i j, deviation ν (f i j) D ≤ ⨆ u, ⨆ v, deviation ν (f u v) D := by
  intro Z I J _ ν _ m D f B hm hb hi hf i j
  letI : Nonempty J := ⟨j⟩
  have h (x y) := deviation_size ν D (f x y) B hm hb (hi x y) (hf x y)
  have h₁ : BddAbove (Set.range fun y => deviation ν (f i y) D) := by
    refine ⟨2*B,?_⟩
    rintro _ ⟨y,rfl⟩
    exact h i y
  have h₂ : BddAbove (Set.range fun x => ⨆ y, deviation ν (f x y) D) := by
    refine ⟨2*B,?_⟩
    rintro _ ⟨x,rfl⟩
    exact ciSup_le (h x)
  exact (le_ciSup h₁ j).trans (le_ciSup h₂ i)

end BanditRLProof.RL.BellmanRank
