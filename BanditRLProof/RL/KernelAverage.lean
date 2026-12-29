import BanditRLProof.RL.ActionPrefixBounds
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Integrate a bounded function of the next action against the policy kernel.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem history_kernel_measurable {α : Type*} [MeasurableSpace α]
    (κ : Kernel (ℕ → α) α) [IsMarkovKernel κ]
    (G : (ℕ → α) → α → ℝ) (hg : Measurable (Function.uncurry G)) :
    Measurable (fun s => ∫ x, G s x ∂κ s) := by
  exact (hg.stronglyMeasurable.integral_kernel_prod_right (κ := κ)).measurable

theorem bounded_kernel_norm {α : Type*} [MeasurableSpace α]
    (κ : Kernel (ℕ → α) α) [IsMarkovKernel κ]
    (G : (ℕ → α) → α → ℝ) (C : ℝ) (hC : ∀ s x, |G s x| ≤ C) (s : ℕ → α) :
    |∫ x, G s x ∂κ s| ≤ C := by
  have hi := norm_integral_le_of_norm_le_const (μ := κ s) (f := G s) (C := C)
    (Filter.Eventually.of_forall fun x => by rw [Real.norm_eq_abs]; exact hC s x)
  simpa only [Real.norm_eq_abs, probReal_univ, mul_one] using hi

theorem sampler_integral {d : ℕ} {D : Set (Fin d → ℝ)}
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s) (h : List Bool) (s : ℕ → ↥D)
    (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G)) :
    (∫ z, G s (f h s z) ∂volume) = ∫ x, G s x ∂κ h s := by
  have ha : Measurable (f h s) := (hf h).comp (measurable_const.prodMk measurable_id)
  have hb : Measurable (G s) := hg.comp (measurable_const.prodMk measurable_id)
  rw [← he h s]
  exact (integral_map ha.aemeasurable hb.aestronglyMeasurable).symm

end BanditRLProof.RL.AngularLower
