import BanditRLProof.RL.LinearSignTransition

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Relate the shifted payoff to the bounded risk.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem vector_shift (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (c : ℝ) (n : ℕ) :
    vectorRisk d X w c n =
      (n:ℝ)*c - ∑ h : List.Vector Bool n, vectorMass d X w h.toList * vectorPay d X w h.toList := by
  unfold vectorRisk
  simp only [mul_sub,sum_sub_distrib,← sum_mul,vector_mass_one d hd X hx w hw,one_mul]

theorem vector_risk_range (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (n : ℕ) :
    vectorRisk d X w (sSup ((fun x => w ⬝ᵥ x) '' pairChoices d)) n ∈ Set.Icc (0:ℝ) (n:ℝ) := by
  rw [pair_best_value d hd w hw]
  obtain ⟨θ,rfl⟩ := hw
  let A := fun h => readPair d (X h)
  have hA : ∀ h, pairVector d (A h) = X h :=
    fun h => read_pair_recovers d _ (hx h)
  rw [vector_risk_angle d hd X A hA θ]
  exact angle_risk_bounds (by omega) A θ n

end BanditRLProof.RL.AngularLower
