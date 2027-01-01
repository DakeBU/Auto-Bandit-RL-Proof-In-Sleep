import BanditRLProof.RL.StageConfidence

open MeasureTheory ProbabilityTheory Metric Set Matrix BanditRLProof.OFUL
open BanditRLProof.RL.Covering
open scoped NNReal ENNReal
open BanditRLProof.RL.StageConfidence

namespace Tests.StageConfidenceCanary

theorem four_budget : (scale 4 : ℝ) = 1/2 := by
  change 1 / Real.sqrt (4:ℕ) = (1:ℝ)/2
  have h : Real.sqrt (4:ℕ) = 2 := by
    convert Real.sqrt_sq (show (0:ℝ) ≤ 2 by norm_num) using 2
    norm_num
  rw [h]

theorem zero_feature_stage {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (F : Filtration ℕ m) :
    let φ := fun (_ _ : Unit) => (0 : EuclideanSpace ℝ (Fin 1))
    let C := valueSet φ (fun _ _ => 0) 1 1 1 1
    let N := coveringNumber (scale 4) C
    let x := fun (_ : ℕ) (_ : Ω) => (0 : Fin 1 → ℝ)
    ∃ E : Set Ω, MeasurableSet E ∧ ENNReal.ofReal (1-1/2) ≤ μ E ∧
      ∀ w ∈ E, ∀ n : ℕ, n ≤ 4 → ∀ f ∈ C,
        let V := Matrix.scalar (Fin 1) (1:ℝ)
        let est := finiteHorizonRidgeEstimate V x (fun _ _ => f ()) n w
        |est ⬝ᵥ 0 - (0 : Fin 1 → ℝ) ⬝ᵥ 0| ≤ radius 1 4 1 1 (1/2) N.toNat *
          confidenceWidth (V + finiteHorizonFeatureGram x n w) 0 := by
  intro φ C N x
  have h := stage_confidence μ F φ (fun _ _ => 0) 1 1 1 1 (1/2) 4
    (fun _ _ => ()) (fun _ _ => ()) (fun _ _ => ()) (fun _ => 0)
    one_pos (by decide) le_rfl le_rfl one_pos one_pos (by norm_num) (by norm_num)
    (by simp [φ]) (by
      intro q b V _ _ _ t
      refine ⟨_,⟨(),rfl⟩,?_⟩
      rintro v ⟨⟨⟩,rfl⟩
      exact le_rfl)
    (fun _ _ => stronglyMeasurable_const) (fun _ _ _ => stronglyMeasurable_const) (by
      rintro f ⟨q,b,V,_,_,_,hf⟩
      obtain ⟨v,⟨⟨_,rfl⟩,_⟩,hval⟩ := hf ()
      constructor
      · simp [euclideanLength]
      · intro i
        rw [condExp_const (F.le i)]
        simp [hval,φ,optimisticScore,linearValue,confidenceWidth])
  obtain ⟨E,hm,hp,he⟩ := h.2.2.2
  exact ⟨E,hm,hp,fun w hw n hn f hf => he w hw n hn f hf () ()⟩

end Tests.StageConfidenceCanary
