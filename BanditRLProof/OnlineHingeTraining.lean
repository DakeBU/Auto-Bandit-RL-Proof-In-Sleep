import BanditRLProof.OnlineHinge
import BanditRLProof.OnlineTrainingTransfer

/-!
Francesco Orabona, arXiv 1912.13213v10, printed pp. 24–25, PDF pp. 36–37.
Labels multiply features. Every allowed support at the margin satisfies the same norm bound.
-/

open MeasureTheory ProbabilityTheory Finset
open BanditRL.OnlineConvex BanditRL.OnlineHuber BanditRL.OnlineSubgradientPolicy
open BanditRL.OnlineSubgradientDescent (SubdifferentiableOn)

noncomputable section
namespace BanditRL.OnlineTraining

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [fd : FiniteDimensional ℝ E]

def labeledHinge {N : ℕ} (z : Fin N → E) (y : Fin N → ℝ) (x : E) (i : Fin N) : ℝ :=
  (sourceHinge (y i • z i) x).toReal

theorem hinge_training_data [MeasurableSpace E] [BorelSpace E] {N : ℕ}
    (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R) :
    (∀ x i, labeledHinge z y x i = max (1 - y i * inner ℝ (z i) x) 0) ∧
    Measurable (fun r : E × Fin N => labeledHinge z y r.1 r.2) ∧
    (∀ i, SubdifferentiableOn fullSpace (fun x => (labeledHinge z y x i : EReal))) ∧
    ∀ i x b, b ∈ SourceSubdifferential (fun v => (labeledHinge z y v i : EReal)) x → ‖b‖ ≤ R := by
  have eq (x : E) (i : Fin N) : labeledHinge z y x i = max (1 - y i * inner ℝ (z i) x) 0 := by
    simp only [labeledHinge, sourceHinge, EReal.toReal_coe, real_inner_smul_left]
  have asE (i : Fin N) :
      (fun x => (labeledHinge z y x i : EReal)) = sourceHinge (y i • z i) := by
    funext x
    simp only [labeledHinge, sourceHinge, EReal.toReal_coe]
  refine ⟨eq, ?_, ?_, ?_⟩
  · simp only [eq]
    have my : Measurable y := Measurable.of_discrete
    have mz : Measurable z := Measurable.of_discrete
    fun_prop
  · intro i
    rw [asE]
    refine ⟨⟨fun x => EReal.coe_ne_bot _, 0, max (1 - inner ℝ (y i • z i) 0) 0, rfl⟩, ?_⟩
    intro x _
    rw [example_2_27]
    split_ifs
    · exact Set.singleton_nonempty _
    · exact ⟨0, 0, ⟨le_rfl, zero_le_one⟩, by simp⟩
    · exact Set.singleton_nonempty _
  · intro i x b hb
    have hv : ‖y i • z i‖ ≤ R := by
      rcases hy i with e | e <;> simpa [e] using hz i
    rw [asE, example_2_27] at hb
    split_ifs at hb
    · rw [Set.mem_singleton_iff] at hb
      rw [hb, norm_zero]
      exact (norm_nonneg _).trans hv
    · obtain ⟨a,ha,rfl⟩ := hb
      rw [norm_neg, norm_smul, Real.norm_eq_abs, abs_of_nonneg ha.1]
      exact (mul_le_of_le_one_left (norm_nonneg _) ha.2).trans hv
    · rw [Set.mem_singleton_iff] at hb
      rwa [hb, norm_neg]

theorem hinge_training_bound [MeasurableSpace E] [BorelSpace E]
    {N T : ℕ} [NeZero N] (hT : 0 < T) (z : Fin N → E) (y : Fin N → ℝ)
    (hy : ∀ i, y i = -1 ∨ y i = 1) (R : ℝ) (hz : ∀ i, ‖z i‖ ≤ R)
    (α : ℕ → ℝ) (hα : ∀ t < T, 0 < α t) (η : ℝ) (hη : 0 < η)
    (p : SupportPolicy (E := E)) (hp : OracleLaw fullSpace p) (u : E) :
    trainingGap (labeledHinge z y) α α η p T u ≤
      (‖u‖ ^ 2 / (2 * η) + η / 2 * (∑ t ∈ range T, (α t * R) ^ 2)) /
        (∑ t ∈ range T, α t) := by
  obtain ⟨_,hf,hs,hb⟩ := hinge_training_data z y hy R hz
  apply training_bound hT (labeledHinge z y) hf hs R hb α hα η hη p _ u
  intro ω
  apply oracle_feedback _ _ _ _ _ (Set.mem_univ _) _ hp
  intro t ht
  exact (positive_rescale
    (fun v => labeledHinge z y v (if h : t < T then ω ⟨t,h⟩ else 0))
    (α t) (hα t ht) (hs _)).1

end BanditRL.OnlineTraining
