import BanditRLProof.RL.KernelBranch
import Mathlib.Tactic

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Normalize the weights of sign prefixes.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem prefix_weight_split {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (h : List Bool) :
    prefixWeight x₀ f w ω (false::h) + prefixWeight x₀ f w ω (true::h) =
      prefixWeight x₀ f w ω h := by
  rw [prefix_weight_step,prefix_weight_step,← mul_add,
    add_comm (BanditRLProof.FixedRegression.signMass _ false),(sign_chance_law _).1,mul_one]

theorem prefix_weight_one {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D)
    (w : Fin d → ℝ) {n : ℕ} (ω : Fin (n+1) → I) (t : ℕ) :
    ∑ h : List.Vector Bool t, prefixWeight x₀ f w ω h.toList = 1 := by
  induction t with
  | zero => simp [prefixWeight,vectorMass]
  | succ t ih =>
    rw [BanditRL.OnlineLearning.GuessingLower.sum_vectors_succ]
    simpa only [prefix_weight_split] using ih

theorem prefix_weight_integrable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (w : Fin d → ℝ) (hu : ∀ x ∈ D, |w ⬝ᵥ x| ≤ 1/2)
    (n : ℕ) (h : List Bool) :
    Integrable (fun ω => prefixWeight x₀ f w ω h) (seedCube (n+1)) := by
  simpa only [mul_one] using weighted_prefix_integrable x₀ f hf w hu n h
    (fun _ => 1) measurable_const 1 (by intro; norm_num)

end BanditRLProof.RL.AngularLower
