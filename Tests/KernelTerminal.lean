import BanditRLProof.RL.KernelTerminal
import Tests.PrefixDistribution
import Tests.BranchDistribution
import Mathlib.Tactic

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace Tests.KernelTerminalCanary

open BanditRLProof.RL.AngularLower Tests.PrefixDistributionCanary Tests.BranchDistributionCanary

theorem terminal_two {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) :
    Measurable (terminalValue (D := D) w 2) := terminal_measurable w 2

theorem zero_time {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (s : ℕ → ↥D) :
    terminalValue w 0 s = 0 := by simp [terminalValue]

theorem one_time {d : ℕ} {D : Set (Fin d → ℝ)} (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (ht : sSup ((fun x => w ⬝ᵥ x) '' D) = 1/2) (s : ℕ → ↥D) : |terminalValue w 1 s| ≤ 1 := by
  simpa using terminal_bound w hu ht 1 s

theorem two_actual_actions {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) :
    (∑ i ∈ range 2, w ⬝ᵥ (pastActions x₀ f ω [false,true] i).val) =
      w ⬝ᵥ (tapedAction x₀ f ω []).val + w ⬝ᵥ (tapedAction x₀ f ω [true]).val := by
  simpa only [List.length_cons,List.length_nil,vectorPay,zero_add] using
    past_pay x₀ f w ω [false,true]

theorem excludes_padding {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D) (x : ↥D) (w : Fin d → ℝ) (ω : Fin 2 → I) :
    terminalValue w 1 (pastActions x₀ (fun _ _ _ => x) ω [true]) =
      (sSup ((fun x => w ⬝ᵥ x) '' D)) - w ⬝ᵥ x.val := by
  have hp := terminal_pay x₀ (fun _ _ _ => x) w ω (n:=1) ⟨[true],rfl⟩
  simpa [vectorPay,tapedAction] using hp

end Tests.KernelTerminalCanary
