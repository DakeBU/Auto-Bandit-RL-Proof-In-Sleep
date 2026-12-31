import BanditRLProof.RL.WeightedTape

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Replace the current tape draw by integration against the action kernel.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem weighted_resample {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool) (hl : h.length ≤ n)
    (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G)) :
    (∫ z, prefixWeight x₀ f w (Function.update ω (tapeSlot n h) z) h * G (pastActions x₀ f (Function.update ω (tapeSlot n h) z) h) (tapedAction x₀ f (Function.update ω (tapeSlot n h) z) h) ∂volume) =
      ∫ z, prefixWeight x₀ f w (Function.update ω (tapeSlot n h) z) h * (∫ x, G (pastActions x₀ f (Function.update ω (tapeSlot n h) z) h) x ∂κ h (pastActions x₀ f (Function.update ω (tapeSlot n h) z) h)) ∂volume := by
  have hi : h.length ≤ (tapeSlot n h).val := (tape_slot_before n h hl).ge
  simp_rw [prefix_weight_update x₀ f w ω h _ hi, past_update x₀ f ω h _ hi,
    taped_update_now x₀ f ω h hl]
  rw [integral_const_mul, sampler_integral κ f hf he h _ G hg,
    integral_const, probReal_univ, one_smul]

theorem weighted_action_kernel {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (n : ℕ) (h : List Bool) (hl : h.length ≤ n)
    (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G))
    (C : ℝ) (hC : ∀ s x, |G s x| ≤ C) :
    (∫ ω, prefixWeight x₀ f w ω h * G (pastActions x₀ f ω h) (tapedAction x₀ f ω h) ∂seedCube (n+1)) =
      ∫ ω, prefixWeight x₀ f w ω h * (∫ x, G (pastActions x₀ f ω h) x ∂κ h (pastActions x₀ f ω h)) ∂seedCube (n+1) := by
  exact seed_cube_replace (tapeSlot n h) _ _
    (weighted_action_integrable x₀ f hf w hu n h G hg C hC)
    (weighted_kernel_integrable x₀ f hf w hu κ n h G hg C hC)
    (fun ω => weighted_resample x₀ f hf w κ he ω h hl G hg)

end BanditRLProof.RL.AngularLower
