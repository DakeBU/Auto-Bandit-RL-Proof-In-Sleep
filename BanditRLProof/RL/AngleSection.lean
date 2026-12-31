import BanditRLProof.RL.AnglePhase

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Recover an angular representative of a feasible vector.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

def readPair (d : ℕ) (x : Fin d → ℝ) (j : Fin (d/2)) : ℝ :=
  pairPhase (x (pairSlots d (.inl (.inl j)))) (x (pairSlots d (.inl (.inr j))))

theorem read_pair_measurable (d : ℕ) : Measurable (readPair d) := by
  apply measurable_pi_lambda
  intro j
  have h : Measurable (fun x : Fin d → ℝ =>
      (x (pairSlots d (.inl (.inl j))),x (pairSlots d (.inl (.inr j))))) :=
    (measurable_pi_apply _).prodMk (measurable_pi_apply _)
  exact pair_phase_measurable.comp h

theorem read_pair_range (d : ℕ) (x : Fin d → ℝ) :
    readPair d x ∈ Set.univ.pi (fun _ => Set.Icc 0 (2*Real.pi)) := by
  exact fun _ _ => pair_phase_range _ _

theorem read_pair_recovers (d : ℕ) (x : Fin d → ℝ) (hx : x ∈ pairChoices d) :
    pairVector d (readPair d x) = x := by
  obtain ⟨a,rfl⟩ := hx
  funext i
  obtain ⟨j,rfl⟩ := (pairSlots d).surjective i
  rcases j with (j|j)|j
  · simp only [pair_first,readPair,pair_second,pair_phase_cos]
  · simp only [pair_second,readPair,pair_first,pair_phase_sin]
  · simp only [pair_unused]

end BanditRLProof.RL.AngularLower
