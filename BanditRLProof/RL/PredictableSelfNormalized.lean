import BanditRLProof.RL.PredictableCrossing

/-!
Agarwal et al., June 27, 2026, Appendix A, Lemma A.9, p. 191, with predictable features in positive dimension.
A single event covers the quadratic and square-root versions, including the empty prefix.
The conditional MGF uses a positive scale and the standard Borel setting of the OFUL library.
-/

open MeasureTheory ProbabilityTheory Matrix BanditRLProof.OFUL
open scoped NNReal ENNReal

noncomputable section

namespace BanditRLProof.RL.SelfNormalized

theorem uniform :
  ∀ {Ω : Type*} [m : MeasurableSpace Ω] [StandardBorelSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] {d : ℕ} (V : Matrix (Fin d) (Fin d) ℝ)
    (F : Filtration ℕ m) (x : ℕ → Ω → Fin d → ℝ) (e : ℕ → Ω → ℝ)
    (s p : ℝ), 0 < d → V.PosDef → 0 < s → 0 < p → p < 1 →
    (∀ i j, StronglyMeasurable[F i] (fun w => x i w j)) →
    StronglyAdapted F (fun t w => match t with
      | 0 => 0
      | i+1 => e i w) →
    (∀ i, HasCondSubgaussianMGF (F i) (F.le i) (e i) (constantSquaredVarianceProxy s i) μ) →
    ENNReal.ofReal (1 - p) ≤ μ {w | ∀ n : ℕ,
      let A := V + finiteHorizonFeatureGram x n w
      let z := finiteHorizonNoiseScore x e n w
      let q := (WithLp.ofLp z) ⬝ᵥ (A⁻¹ *ᵥ (WithLp.ofLp z))
      let b := 2 * Real.log (Real.sqrt A.det / Real.sqrt V.det / p)
      q ≤ s^2 * b ∧ Real.sqrt q ≤ s * Real.sqrt b} := by
  intro Ω m inst μ prob d V F x e s p hd hV hs hp hp' hx he hc
  let c := constantSquaredVarianceProxy s
  let M := finiteHorizonDetRatioInvGramExponential (s^2 • V) x e c
  let E := {w | ∃ n : ℕ, (ENNReal.ofReal p)⁻¹ ≤ M n w}
  have hV' := sq_smul_posDef s hs V hV
  have hE : μ E ≤ ENNReal.ofReal p :=
    crossing μ (s^2 • V) F x e c p hd hV' hp hx he hc
  have hmeas : MeasurableSet E := by
    simp only [E, Set.setOf_exists]
    refine MeasurableSet.iUnion (fun n => measurableSet_le measurable_const ?_)
    exact (prefix_measurable _ hV' F x e c hx he n).mono (F.le n) le_rfl
  have hmass : ENNReal.ofReal (1 - p) ≤ μ Eᶜ := by
    rw [ENNReal.ofReal_sub _ hp.le, ENNReal.ofReal_one,
      measure_compl hmeas (measure_ne_top _ _),measure_univ]
    exact tsub_le_tsub_left hE 1
  refine hmass.trans (measure_mono ?_)
  intro w hw n
  let A := V + finiteHorizonFeatureGram x n w
  let z := finiteHorizonNoiseScore x e n w
  let q := (WithLp.ofLp z) ⬝ᵥ (A⁻¹ *ᵥ (WithLp.ofLp z))
  let b := 2 * Real.log (Real.sqrt A.det / Real.sqrt V.det / p)
  have hA : A.PosDef := hV.add_posSemidef (finiteHorizonFeatureGram_posSemidef x n w)
  have hq : q ≤ s^2 * b := by
    by_contra! hbad
    apply hw
    refine ⟨n,?_⟩
    apply invOfReal_le_gaussianDetRatioExponential_of_invGramQuadratic_gt
      _ _ hV' (finiteHorizonVarianceGram_posSemidef x c n w) z p hp
    have hscale : s^2 • V + finiteHorizonVarianceGram x c n w = s^2 • A := by
      unfold A c
      rw [finiteHorizonVarianceGram_constantSquared_eq_smul_featureGram s hs, smul_add]
    rw [hscale, dotProduct_sq_smul_inv_mulVec s hs A hA,
      det_sq_smul_div_det_sq_smul s hs A V, Real.sqrt_div hA.det_pos.le]
    apply (lt_div_iff₀ (sq_pos_of_pos hs)).mpr
    exact (mul_comm b (s^2)).trans_lt hbad
  refine ⟨hq, ?_⟩
  simpa only [Real.sqrt_mul (sq_nonneg s), Real.sqrt_sq hs.le] using
    Real.sqrt_le_sqrt hq

end BanditRLProof.RL.SelfNormalized
