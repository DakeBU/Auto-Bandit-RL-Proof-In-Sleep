import BanditRLProof.RL.AngleSection

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Obtain a compact action set and pull vector decisions back to the angles.
-/

open Matrix Finset MeasureTheory
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem pair_image_box (d : ℕ) :
    pairChoices d = pairVector d '' (Set.univ.pi (fun _ => Set.Icc 0 (2*Real.pi))) := by
  apply Set.Subset.antisymm
  · exact fun x hx => ⟨readPair d x,read_pair_range d x,read_pair_recovers d x hx⟩
  · rintro _ ⟨a,_,rfl⟩
    exact ⟨a,rfl⟩

theorem pair_choices_compact (d : ℕ) : IsCompact (pairChoices d) := by
  rw [pair_image_box]
  exact (isCompact_univ_pi fun _ => isCompact_Icc).image (pair_vector_continuous d)

theorem pair_choices_nonempty (d : ℕ) : (pairChoices d).Nonempty := by
  exact ⟨pairVector d 0,0,rfl⟩

theorem read_pair_policy {Ω : Type*} [MeasurableSpace Ω] (d : ℕ)
    (X : Ω → List Bool → Fin d → ℝ) (hX : ∀ h, Measurable (fun ω => X ω h))
    (hx : ∀ ω h, X ω h ∈ pairChoices d) :
    ∃ A : Ω → List Bool → Fin (d/2) → ℝ,
      (∀ h, Measurable (fun ω => A ω h)) ∧
      (∀ ω h, pairVector d (A ω h) = X ω h) := by
  exact ⟨fun ω h => readPair d (X ω h),
    fun h => (read_pair_measurable d).comp (hX h),
    fun ω h => read_pair_recovers d (X ω h) (hx ω h)⟩

end BanditRLProof.RL.AngularLower
