import BanditRLProof.RL.KernelTerminal

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Integrate each path contribution once and compare the two risks.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def kernelRisk {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) (w : Fin d → ℝ) (n : ℕ) : ℝ :=
  ∑ h : List.Vector Bool n, signBranch x₀ κ w h.toList (terminalValue (D := D) w n)

theorem kernel_term_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (n : ℕ) (h : List.Vector Bool n) :
    Integrable (fun ω => prefixWeight x₀ f w ω h.toList * ((n:ℝ)*(sSup ((fun x => w ⬝ᵥ x) '' D)) - vectorPay d (fun k => (tapedAction x₀ f ω k).val) w h.toList)) (seedCube (n+1)) := by
  have hi := weighted_prefix_integrable x₀ f hf w hu n h.toList
    (fun ω => terminalValue w n (pastActions x₀ f ω h.toList))
    ((terminal_measurable w n).comp (past_measurable x₀ f hf n h.toList)) n
    (fun ω => terminal_bound w hu ht n _)
  simpa only [terminal_pay x₀ f w _ h] using hi

theorem kernel_term_tape {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (n : ℕ) (h : List.Vector Bool n) :
    signBranch x₀ κ w h.toList (terminalValue (D := D) w n) =
      ∫ ω, prefixWeight x₀ f w ω h.toList * ((n:ℝ)*(sSup ((fun x => w ⬝ᵥ x) '' D)) - vectorPay d (fun k => (tapedAction x₀ f ω k).val) w h.toList) ∂seedCube (n+1) := by
  simpa only [terminal_pay x₀ f w _ h] using branch_tape x₀ f hf κ he w hu n
    h.toList (by simp) (terminalValue w n) (terminal_measurable w n) n
    (terminal_bound w hu ht n)

theorem kernel_risk_tape {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)]
    (he : ∀ h s, (volume : Measure I).map (f h s) = κ h s)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (n : ℕ) :
    kernelRisk x₀ κ w n = ∫ ω, vectorRisk d (fun k => (tapedAction x₀ f ω k).val) w (sSup ((fun x => w ⬝ᵥ x) '' D)) n ∂seedCube (n+1) := by
  unfold kernelRisk vectorRisk
  simp_rw [kernel_term_tape x₀ f hf κ he w hu ht n]
  exact (integral_finset_sum univ
    (fun h _ => kernel_term_integrable x₀ f hf w hu ht n h)).symm

end BanditRLProof.RL.AngularLower
