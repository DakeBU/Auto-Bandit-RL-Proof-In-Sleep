import BanditRLProof.OnlineHingeTraining

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Keep the weighted training losses fixed while scaling the output weights. Handle zero features separately.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

theorem trajectory_hinge [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 < α t) (η : ℝ) (hη : 0 < η)
    (p : SupportPolicy (E := E))
    (hp : ∀ ω : Fin T → Fin N, LegalFeedback fullSpace (fun _ => η)
      (tapeLoss (labeledHinge z y) α ω) 0 p T) (u : E) :
    trainingGap (labeledHinge z y) α α η p T u ≤
      (‖u‖ ^ 2 / (2 * η) + η / 2 * (∑ t ∈ range T, (α t * R) ^ 2)) /
        (∑ t ∈ range T, α t) := by
  obtain ⟨_,hf,hs,hb⟩ := hinge_training_data z y hy R hz
  exact training_bound hT (labeledHinge z y) hf hs R hb α hα η hη p hp u

theorem average_scale {N : ℕ} [NeZero N] (f : E → Fin N → ℝ) (α β : ℕ → ℝ)
    (c : ℝ) (hc : c ≠ 0) (η : ℝ) (p : SupportPolicy (E := E)) (T : ℕ) (u : E) :
    trainingGap f α (fun t => c * β t) η p T u = trainingGap f α β η p T u := by
  have same (v : ℕ → E) :
      (range T).centerMass (fun t => c * β t) v = (range T).centerMass β v :=
    Finset.centerMass_smul_left (t := range T) (w := β) (z := v) hc
  unfold trainingGap
  simp_rw [same]

theorem zero_features {N : ℕ} [NeZero N] (z : Fin N → E) (y : Fin N → ℝ)
    (hz : ∀ i, ‖z i‖ ≤ 0)
    (α β : ℕ → ℝ) (η : ℝ) (p : SupportPolicy (E := E)) (T : ℕ) (u : E) :
    (∀ x, empirical (labeledHinge z y) x = 1) ∧ trainingGap (labeledHinge z y) α β η p T u = 0 := by
  have zero (i : Fin N) : z i = 0 := norm_le_zero_iff.mp (hz i)
  have same (x : E) : empirical (labeledHinge z y) x = 1 := by
    have hn : (N : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne N
    simp [empirical, labeledHinge, zero, sourceHinge, hn]
  exact ⟨same, by simp [trainingGap, same]⟩

end BanditRL.OnlineTraining
