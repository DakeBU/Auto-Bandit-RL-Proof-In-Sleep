import BanditRLProof.RL.PrefixDistribution

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Recover a finite distribution on complete sign paths.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem sign_branch_probability {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (h : List.Vector Bool n) :
    signBranch x₀ κ w h.toList (fun _ => 1) = ∫ ω, prefixWeight x₀ f w ω h.toList ∂seedCube (n+1) := by
  simpa only [mul_one] using branch_tape x₀ f hf κ he w hu n h.toList
    (by simp) (fun _ => 1) measurable_const 1 (by intro; norm_num)

theorem sign_branch_positive {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (h : List.Vector Bool n) : 0 < signBranch x₀ κ w h.toList (fun _ => 1) := by
  letI := seed_cube_probability (n+1)
  rw [sign_branch_probability x₀ f hf κ he w hu n h]
  have hp (ω : Fin (n+1) → I) := (prefix_weight_interval x₀ f w hu ω h.toList).1
  rw [integral_pos_iff_support_of_nonneg (fun ω => (hp ω).le)
    (prefix_weight_integrable x₀ f hf w hu n h.toList)]
  have hs : Function.support (fun ω : Fin (n+1) → I =>
      prefixWeight x₀ f w ω h.toList) = Set.univ := by
    ext ω
    exact ⟨fun _ => Set.mem_univ _,fun _ => (hp ω).ne'⟩
  rw [hs,measure_univ]
  exact one_pos

theorem sign_branch_distribution {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) :
    BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool n))
      (fun h => signBranch x₀ κ w h.toList (fun _ => 1)) := by
  letI := seed_cube_probability (n+1)
  refine ⟨fun h _ => (sign_branch_positive x₀ f hf κ he w hu n h).le,?_⟩
  simp_rw [sign_branch_probability x₀ f hf κ he w hu n]
  rw [← integral_finset_sum _ (fun h _ => prefix_weight_integrable x₀ f hf w hu n h.toList)]
  simp only [prefix_weight_one,integral_const,probReal_univ,one_smul]

end BanditRLProof.RL.AngularLower
