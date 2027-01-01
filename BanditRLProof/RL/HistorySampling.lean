import BanditRLProof.RL.HistoryRandomness

/-!
Independent sign-model argument related to Agarwal, Brantley, Jiang, Kakade and Sun, June 27, 2026, pp. 67–68.
Sample a measurable action kernel from the current draw.
-/

open Matrix Finset MeasureTheory ProbabilityTheory unitInterval
noncomputable section
namespace BanditRLProof.RL.AngularLower

theorem action_sampler {d : ℕ} {D : Set (Fin d → ℝ)} (hD : D.Nonempty) (hc : IsCompact D)
    (κ : List Bool → Kernel (ℕ → ↥D) ↥D) [∀ h, IsMarkovKernel (κ h)] :
    ∃ f : List Bool → (ℕ → ↥D) → I → ↥D,
      (∀ h, Measurable (Function.uncurry (f h))) ∧
      ∀ h s, (volume : Measure I).map (f h s) = κ h s := by
  letI : Nonempty ↥D := hD.to_subtype
  letI : PolishSpace ↥D := hc.isClosed.polishSpace
  choose f hf he using (fun h => (κ h).exists_measurable_map_eq_unitInterval)
  exact ⟨f,hf,he⟩

theorem vector_tape_measurable {d : ℕ} {D : Set (Fin d → ℝ)} (x₀ : ↥D)
    (f : List Bool → (ℕ → ↥D) → I → ↥D) (hf : ∀ h, Measurable (Function.uncurry (f h)))
    (n : ℕ) (h : List Bool) :
    Measurable (fun ω : Fin (n+1) → I => (tapedAction x₀ f ω h).val) := by
  exact measurable_subtype_coe.comp (taped_measurable x₀ f hf n h)

end BanditRLProof.RL.AngularLower
