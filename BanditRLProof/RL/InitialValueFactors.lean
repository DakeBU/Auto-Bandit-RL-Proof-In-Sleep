import BanditRLProof.RL.EuclideanFactors
import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
Agarwal et al., June 27, 2026. Proposition 8.12, p. 103. One common initial probability law
admits a constant unit row in every positive dimension.
-/

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section

namespace BanditRLProof.RL.BellmanRank

theorem initial_value_factors :
  ∀ {S F : Type*} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ] (d : ℕ)
    (B c : ℝ) (r : F → S → ℝ), 0 < d → 1 ≤ B → 1 ≤ c →
    (∀ g, Integrable (r g) μ) → (∀ g s, |r g s| ≤ c) →
    ∃ u : EuclideanSpace ℝ (Fin d), ‖u‖ = 1 ∧
      factors (fun (_ : F) g => ∫ s, r g s ∂μ)
        (fun _ => u) (fun g => (∫ s, r g s ∂μ) • u) 1 (B*c) := by
  intro S F _ μ hp d B c r hd hB hc hi hb
  let u := EuclideanSpace.single (⟨0,hd⟩ : Fin d) (1:ℝ)
  have hu : ‖u‖ = 1 := by simp [u]
  refine ⟨u,hu,le_rfl,one_le_mul_of_one_le_of_one_le hB hc,fun _ => hu.le,?_,?_⟩
  · intro g
    rw [norm_smul,hu,mul_one]
    have he := (norm_integral_le_integral_norm (r g) (μ := μ)).trans
      (integral_mono (hi g).norm (integrable_const c)
        (fun s => (Real.norm_eq_abs _).trans_le (hb g s)))
    exact (show ‖∫ s, r g s ∂μ‖ ≤ c by simpa using he).trans
      (le_mul_of_one_le_left (zero_le_one.trans hc) hB)
  · intro f g
    rw [real_inner_smul_right,real_inner_self_eq_norm_sq,hu,one_pow,mul_one]

end BanditRLProof.RL.BellmanRank
