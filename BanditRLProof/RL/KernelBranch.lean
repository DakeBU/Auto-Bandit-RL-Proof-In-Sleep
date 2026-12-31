import BanditRLProof.RL.KernelContinuation

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Compare the branch recursion with a weighted tape integral.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def signBranch {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D)
    (w : Fin d → ℝ) : List Bool → ((ℕ → ↥D) → ℝ) → ℝ
  | [], F => F (fun _ => x₀)
  | b :: h, F => signBranch x₀ κ w h
      (fun s => ∫ x, nextValue w b F s x ∂κ h s)

theorem sign_branch_step {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D)
    (w : Fin d → ℝ) (b : Bool) (h : List Bool) (F : (ℕ → ↥D) → ℝ) :
    signBranch x₀ κ w (b::h) F =
      signBranch x₀ κ w h (fun s => ∫ x, nextValue w b F s x ∂κ h s) := by
  rw [signBranch]

theorem tape_branch_step {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (b : Bool) (h : List Bool) (hl : h.length ≤ n)
    (F : (ℕ → ↥D) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ s, |F s| ≤ C) :
    (∫ ω, prefixWeight x₀ f w ω (b::h) * F (pastActions x₀ f ω (b::h)) ∂seedCube (n+1)) =
      ∫ ω, prefixWeight x₀ f w ω h *
        (∫ x, nextValue w b F (pastActions x₀ f ω h) x ∂κ h (pastActions x₀ f ω h))
        ∂seedCube (n+1) := by
  have hr := weighted_action_kernel x₀ f hf w hu κ he n h hl (nextValue w b F)
    (next_measurable w b F hF) C (next_bound w hu b F C hC)
  simpa only [prefix_weight_step,past_step,nextValue,mul_assoc] using hr

theorem branch_tape {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (h : List Bool) (hl : h.length ≤ n+1)
    (F : (ℕ → ↥D) → ℝ) (hF : Measurable F)
    (C : ℝ) (hC : ∀ s, |F s| ≤ C) :
    signBranch x₀ κ w h F =
      ∫ ω, prefixWeight x₀ f w ω h * F (pastActions x₀ f ω h) ∂seedCube (n+1) := by
  induction h generalizing F with
  | nil =>
    letI := seed_cube_probability (n+1)
    simp [signBranch, prefixWeight, vectorMass, pastActions]
  | cons b h ih =>
    rw [List.length_cons] at hl
    rw [sign_branch_step, tape_branch_step x₀ f hf κ he w hu n b h (by omega) F hF C hC]
    exact ih (by omega) _ (next_average_measurable (κ h) w b F hF)
      (next_average_bound (κ h) w hu b F C hC)

end BanditRLProof.RL.AngularLower
