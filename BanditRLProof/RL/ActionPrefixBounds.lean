import BanditRLProof.RL.ActionPrefixWeight

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Bound the factors in the prefix weight.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem sign_weight_interval (u : ℝ) (hu : |u| ≤ 1/2) (b : Bool) :
    BanditRLProof.FixedRegression.signMass u b ∈ Set.Ioc (0:ℝ) 1 := by
  refine ⟨sign_chance_pos u hu b,?_⟩
  have h := (sign_chance_law u).1
  have ha := sign_chance_pos u hu true
  have hb := sign_chance_pos u hu false
  cases b <;> linarith only [h,ha,hb]

theorem prefix_weight_interval {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool) :
    prefixWeight x₀ f w ω h ∈ Set.Ioc (0:ℝ) 1 := by
  induction h with
  | nil => exact ⟨one_pos,le_rfl⟩
  | cons b h ih =>
    rw [prefix_weight_step]
    have hu' := sign_weight_interval _ (hu _ (tapedAction x₀ f ω h).property) b
    exact ⟨mul_pos ih.1 hu'.1,(mul_le_of_le_one_right ih.1.le hu'.2).trans ih.2⟩

end BanditRLProof.RL.AngularLower
