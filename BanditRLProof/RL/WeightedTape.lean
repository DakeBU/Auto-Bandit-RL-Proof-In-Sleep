import BanditRLProof.RL.KernelAverage

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Keep the history weight integrable under both samplers.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem weighted_prefix_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (h : List Bool)
    (p : (Fin (n+1) → I) → ℝ) (hp : Measurable p) (C : ℝ) (hC : ∀ ω, |p ω| ≤ C) :
    Integrable (fun ω => prefixWeight x₀ f w ω h * p ω) (seedCube (n+1)) := by
  letI := seed_cube_probability (n+1)
  refine (integrable_const C).mono'
    ((prefix_weight_measurable x₀ f hf w n h).mul hp).aestronglyMeasurable ?_
  filter_upwards with ω
  have hw := prefix_weight_interval x₀ f w hu ω h
  rw [Real.norm_eq_abs,abs_mul,abs_of_pos hw.1]
  exact (mul_le_of_le_one_left (abs_nonneg _) hw.2).trans (hC ω)

theorem weighted_action_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (h : List Bool) (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G))
    (C : ℝ) (hC : ∀ s x, |G s x| ≤ C) :
    Integrable (fun ω => prefixWeight x₀ f w ω h * G (pastActions x₀ f ω h) (tapedAction x₀ f ω h)) (seedCube (n+1)) := by
  exact weighted_prefix_integrable x₀ f hf w hu n h _
    (hg.comp ((past_measurable x₀ f hf n h).prodMk (taped_measurable x₀ f hf n h)))
    C (fun _ => hC _ _)

theorem weighted_kernel_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] (n : ℕ) (h : List Bool)
    (G : (ℕ → ↥D) → ↥D → ℝ) (hg : Measurable (Function.uncurry G))
    (C : ℝ) (hC : ∀ s x, |G s x| ≤ C) :
    Integrable (fun ω => prefixWeight x₀ f w ω h * (∫ x, G (pastActions x₀ f ω h) x ∂κ h (pastActions x₀ f ω h)))
      (seedCube (n+1)) := by
  exact weighted_prefix_integrable x₀ f hf w hu n h _
    ((history_kernel_measurable (κ h) G hg).comp (past_measurable x₀ f hf n h))
    C (fun _ => bounded_kernel_norm (κ h) G C hC _)

end BanditRLProof.RL.AngularLower
