import BanditRLProof.RL.LinearSignRisk

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Verify the finite sign distribution and its conditional probabilities.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem vector_mass_pos (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (h : List Bool) : 0 < vectorMass d X w h := by
  induction h with
  | nil => exact one_pos
  | cons b h ih =>
    rw [vectorMass]
    exact mul_pos ih (sign_chance_pos _ ((pair_legal d hd w hw).2 _ (hx h)) b)

theorem vector_mass_one (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (n : ℕ) :
    ∑ h : List.Vector Bool n, vectorMass d X w h.toList = 1 := by
  obtain ⟨θ,rfl⟩ := hw
  let A := fun h => readPair d (X h)
  have hA : ∀ h, pairVector d (A h) = X h :=
    fun h => read_pair_recovers d _ (hx h)
  simp_rw [vector_mass_angle d X A hA θ]
  exact (angular_distribution (by omega) A θ n).sum_eq_one

theorem vector_mass_next (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (h : List Bool) (b : Bool) :
    vectorMass d X w (b::h) / vectorMass d X w h = (signExperiment (w ⬝ᵥ X h)).real {b} := by
  rw [vectorMass,sign_law_atom _ ((pair_legal d hd w hw).2 _ (hx h))]
  exact mul_div_cancel_left₀ _ (vector_mass_pos d hd X hx w hw h).ne'

theorem vector_mass_distribution (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (n : ℕ) :
    BanditRLProof.Exp3.FiniteActionDistribution (univ : Finset (List.Vector Bool n))
      (fun h => vectorMass d X w h.toList) := by
  exact ⟨fun h _ => (vector_mass_pos d hd X hx w hw h.toList).le,
    vector_mass_one d hd X hx w hw n⟩

theorem vector_conditional (d : ℕ) (hd : 2 ≤ d) (X : List Bool → Fin d → ℝ) (hx : ∀ h, X h ∈ pairChoices d)
    (w : Fin d → ℝ) (hw : w ∈ Set.range (pairWeight d)) (h : List Bool) (f : Bool → ℝ) :
    ∑ b, vectorMass d X w (b::h) * f b =
      vectorMass d X w h * ∫ b, f b ∂signExperiment (w ⬝ᵥ X h) := by
  rw [signExperiment,BanditRLProof.Exp3.integral_finiteActionMeasure_eq_sum _ _
    (sign_law_distribution _ ((pair_legal d hd w hw).2 _ (hx h))),mul_sum]
  simp only [vectorMass,mul_assoc]

end BanditRLProof.RL.AngularLower
