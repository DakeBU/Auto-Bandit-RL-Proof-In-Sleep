import BanditRLProof.RL.AngleLinear

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Evaluate the attainable optimum and the loss of alignment.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def pairChoices (d : ℕ) : Set (Fin d → ℝ) :=
  Set.range (pairVector d)

theorem pair_mean_range (d : ℕ) (hd : 2 ≤ d) (θ : Fin (d/2) → ℝ)
    (x : Fin d → ℝ) (hx : x ∈ pairChoices d) : |pairWeight d θ ⬝ᵥ x| ≤ 1/2 := by
  obtain ⟨a,rfl⟩ := hx
  rw [pair_linear]
  exact circle_mean_abs (by omega) _ _

theorem pair_top (d : ℕ) (hd : 2 ≤ d) (θ : Fin (d/2) → ℝ) :
    pairVector d θ ∈ pairChoices d ∧ pairWeight d θ ⬝ᵥ pairVector d θ = 1/2 ∧
      ∀ x ∈ pairChoices d, pairWeight d θ ⬝ᵥ x ≤ pairWeight d θ ⬝ᵥ pairVector d θ := by
  have h : pairWeight d θ ⬝ᵥ pairVector d θ = 1/2 := by
    rw [pair_linear,circle_aligned (by omega)]
  refine ⟨⟨θ,rfl⟩,h,fun x hx => ?_⟩
  rw [h]
  exact (abs_le.mp (pair_mean_range d hd θ x hx)).2

theorem pair_separation (d : ℕ) (hd : 2 ≤ d) (θ a : Fin (d/2) → ℝ) :
    pairWeight d θ ⬝ᵥ pairVector d θ - pairWeight d θ ⬝ᵥ pairVector d a =
      1/2 - circleMean a θ := by
  rw [(pair_top d hd θ).2.1,pair_linear]

end BanditRLProof.RL.AngularLower
