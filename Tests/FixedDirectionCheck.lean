import BanditRLProof.RL.FixedDirectionCheck
import Tests.VarianceComparison

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary Tests.VariationSampling
noncomputable section
namespace Tests.FixedCanary

theorem fixed_bits :
    ∃ E : Set (Fin 10000 → Bool), MeasurableSet E ∧ 3/4 ≤ law.real E ∧
      ∀ ω ∈ E, ∀ x, |rowShift model (sampledKernel draws ω) (topV model reward 0) x| < 1/16 := by
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  obtain ⟨hi,hl⟩ := draw_law
  obtain ⟨E,hm,hp,h⟩ := fixed_check_results law model draws reward 0 (1/4)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) hi hl
    hr le_rfl zero_lt_one (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨E,hm,by linarith,?_⟩
  intro ω hw x
  let v := topV model reward 0
  let H := sampledKernel draws ω
  have bv (s) : v s ∈ Set.Icc 0 1 := by
    obtain ⟨f,hf⟩ := optimal_rule model hr le_rfl zero_lt_one
    unfold v
    rw [← hf,deterministic_consistency model f hr le_rfl zero_lt_one]
    simpa using actionValue_bounds model (Kernel.deterministic f (measurable_of_countable f))
      hr le_rfl zero_lt_one (s,f s)
  have hv : rowVariance H v x ≤ 1/4 := by
    have a := integral_mono (table_integrable (fun s => (v s)^2) (H x))
      (table_integrable v (H x)) (by
        intro s
        change (v s)^2 ≤ v s
        nlinarith only [(bv s).1,(bv s).2])
    unfold rowVariance
    nlinarith only [a,sq_nonneg ((∫ s,v s ∂H x) - 1/2)]
  let z := Real.log (4 * Fintype.card Bool * Fintype.card Unit / (1/4)) / (↑(10000:ℕ) : ℝ)
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hu : z ≤ (35:ℝ)/100000 := by
    unfold z
    rw [show (4 * (Fintype.card Bool:ℝ) * Fintype.card Unit / (1/4)) = 2^5 by norm_num,
      Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have hb : Real.sqrt (32 * rowVariance H v x * z) < 11/200 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 11/200)).mpr
    linarith only [mul_le_mul_of_nonneg_right hv hz,hu]
  apply lt_of_le_of_lt (h ω hw x)
  change Real.sqrt (32 * rowVariance H v x * z) + 16 * (1-0)⁻¹ * z < 1/16
  linarith only [hb,hu]

end Tests.FixedCanary
