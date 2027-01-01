import BanditRLProof.RL.LinearSignComparator
import Tests.LinearSignRisk
import Tests.LinearSignTransition
import Mathlib.Tactic

open Matrix Finset MeasureTheory
noncomputable section
namespace Tests.LinearSignComparatorCanary

open BanditRLProof.RL.AngularLower Tests.LinearSignRiskCanary Tests.LinearSignTransitionCanary

theorem zero_time (X : List Bool → Fin 2 → ℝ) (w : Fin 2 → ℝ) (c : ℝ) :
    vectorRisk 2 X w c 0 = 0 := by simp [vectorRisk,vectorPay]

theorem zero_comparator (θ : Fin 1 → ℝ) (n : ℕ) :
    vectorRisk 2 (fun _ => pairVector 2 θ) (pairWeight 2 θ) 0 n =
    -∑ h : List.Vector Bool n, vectorMass 2 (fun _ => pairVector 2 θ) (pairWeight 2 θ) h.toList *
      vectorPay 2 (fun _ => pairVector 2 θ) (pairWeight 2 θ) h.toList := by
  rw [vector_shift 2 (by decide) (fun _ => pairVector 2 θ) (fun _ => ⟨θ,rfl⟩) (pairWeight 2 θ) ⟨θ,rfl⟩]
  simp

theorem one_step_bound (X : List Bool → Fin 5 → ℝ) (hx : ∀ h, X h ∈ pairChoices 5)
    (θ : Fin 2 → ℝ) :
    vectorRisk 5 X (pairWeight 5 θ)
      (sSup ((fun x => pairWeight 5 θ ⬝ᵥ x) '' pairChoices 5)) 1 ∈ Set.Icc (0:ℝ) 1 := by
  simpa using vector_risk_range 5 (by decide) X hx _ ⟨θ,rfl⟩ 1

end Tests.LinearSignComparatorCanary
