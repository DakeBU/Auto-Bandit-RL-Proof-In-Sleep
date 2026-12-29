import BanditRLProof.RL.ActionTapeLaw

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Record the weight of a prefix before sampling the next action.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

def prefixWeight {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool) : ℝ :=
  vectorMass d (fun k => (tapedAction x₀ f ω k).val) w h

theorem prefix_weight_step {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (b : Bool) (h : List Bool) :
    prefixWeight x₀ f w ω (b :: h) = prefixWeight x₀ f w ω h *
      BanditRLProof.FixedRegression.signMass (w ⬝ᵥ (tapedAction x₀ f ω h).val) b := by
  rfl

theorem prefix_weight_update {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool)
    (i : Fin (n+1)) (hi : h.length ≤ i.val) (z : I) :
    prefixWeight x₀ f w (Function.update ω i z) h = prefixWeight x₀ f w ω h := by
  induction h with
  | nil => rfl
  | cons b h ih =>
    rw [List.length_cons] at hi
    rw [prefix_weight_step,prefix_weight_step,ih (by omega),
      taped_update_later x₀ f ω h i (by omega)]

theorem prefix_weight_measurable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (n : ℕ) (h : List Bool) :
    Measurable (fun ω : Fin (n+1) → I => prefixWeight x₀ f w ω h) := by
  have h₁ := seed_vector_mass d
    (fun (ω : Fin (n+1) → I) k => (tapedAction x₀ f ω k).val)
    (vector_tape_measurable x₀ f hf n) h
  exact h₁.comp (measurable_id.prodMk measurable_const)

end BanditRLProof.RL.AngularLower
