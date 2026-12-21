import BanditRLProof.RL.UniformNet

open MeasureTheory ProbabilityTheory Set Metric Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal
open BanditRLProof.RL.UniformNoise

namespace Tests.UniformNetCanary

theorem countable_pairs {Ω S : Type*} [MeasurableSpace Ω] [TopologicalSpace S]
    (μ : Measure Ω) (C : Set (BoundedContinuousFunction S ℝ)) (hc : C.Countable)
    (e : BoundedContinuousFunction S ℝ → ℕ → Ω → ℝ)
    (h : ∀ f ∈ C, ∀ g ∈ C, ∀ t, ∀ᵐ w ∂μ, |e f t w - e g t w| ≤ 2 * dist f g) :
    ∀ᵐ w ∂μ, ∀ f ∈ C, ∀ g ∈ C, ∀ t, |e f t w - e g t w| ≤ 2 * dist f g := by
  haveI := hc.to_subtype
  have a : ∀ᵐ w ∂μ, ∀ f g : ↥C, ∀ t, |e f t w - e g t w| ≤ 2 * dist f.val g.val :=
    ae_all_iff.mpr fun f => ae_all_iff.mpr fun g => ae_all_iff.mpr
      (h _ f.property _ g.property)
  exact a.mono fun w hw f hf g hg => hw ⟨f,hf⟩ ⟨g,hg⟩

theorem singleton_path {Ω S : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    [TopologicalSpace S] (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m)
    (f : BoundedContinuousFunction S ℝ) (x : ℕ → Ω → Fin 1 → ℝ)
    (hx : ∀ t j, StronglyMeasurable[F t] (fun w => x t w j)) :
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-1/2) ≤ μ E ∧
      ∀ w ∈ E, ∀ n : ℕ,
        let V := Matrix.scalar (Fin 1) (1:ℝ)
        let M := V + finiteHorizonFeatureGram x n w
        let y := finiteHorizonNoiseScore x (fun _ _ => 0) n w
        matrixNorm M⁻¹ y ≤ 1 * Real.sqrt (2 * Real.log
          (Real.sqrt M.det / Real.sqrt V.det * 1 / (1/2))) +
            2 * (1:ℝ) * Real.sqrt n := by
  classical
  obtain ⟨E,hm,hp,h⟩ := simultaneous μ F x {f} {f} (fun _ _ _ => 0) 1 1 (1/2) 1
    one_pos one_pos one_pos (by norm_num) (by norm_num) one_pos le_rfl
    (by simp) (by simp) (by simp) hx (by
      intro g _ i
      exact ⟨stronglyMeasurable_const,by change μ[(0 : Ω → ℝ) | F i] =ᵐ[μ] 0; rw [condExp_zero],
        Filter.Eventually.of_forall fun _ => by norm_num⟩)
    (Filter.Eventually.of_forall fun _ _ _ _ _ _ => by simp)
  exact ⟨E,hm,hp,fun w hw n => by simpa using h w hw n f (by simp)⟩

end Tests.UniformNetCanary
