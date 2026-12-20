import BanditRLProof.RL.EmpiricalDirection
import Tests.VarianceComparison

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary Tests.VariationSampling
noncomputable section
namespace Tests.EmpiricalCanary

theorem rates {z : ℝ} (hz : 0 ≤ z) (hu : z ≤ (42:ℝ)/100000) :
    12 * Real.sqrt (1/4*z) + (12*z^((3:ℝ)/4) + 12*z) < 1/6 ∧
    12*z^((3:ℝ)/4) + 12*z < 1/24 := by
  have h : Real.sqrt (1/4*z) ≤ 41/4000 := by
    apply Real.sqrt_le_iff.mpr
    constructor <;> linarith
  have b : z^((3:ℝ)/4) ≤ 3/1000 := by
    apply le_of_pow_le_pow_left₀ (by decide : (4:ℕ) ≠ 0) (by norm_num)
    rw [← Real.rpow_mul_natCast hz,show (3:ℝ)/4 * ↑(4:ℕ) = ↑(3:ℕ) by norm_num,
      Real.rpow_natCast]
    exact (pow_le_pow_left₀ hz hu 3).trans (by norm_num)
  constructor <;> linarith only [h,b,hu]

theorem shared_error :
    ∃ E : Set (Fin 10000 → Bool), MeasurableSet E ∧ 5/8 ≤ law.real E ∧
      ∀ ω ∈ E, ∀ x, |rowShift model (sampledKernel draws ω) (topV model reward 0) x| < 1/6 := by
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  obtain ⟨hi,hl⟩ := draw_law
  obtain ⟨E,hm,hp,h⟩ := empirical_results law model draws reward 0 (3/8)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) hi hl
    hr le_rfl zero_lt_one (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨E,hm,by linarith,?_⟩
  intro ω hw x
  let H := sampledKernel draws ω
  let v := topV H reward 0
  have bv (s) : v s ∈ Set.Icc 0 1 := by
    obtain ⟨f,hf⟩ := optimal_rule H hr le_rfl zero_lt_one
    unfold v
    rw [← hf,deterministic_consistency H f hr le_rfl zero_lt_one]
    simpa using actionValue_bounds H (Kernel.deterministic f (measurable_of_countable f))
      hr le_rfl zero_lt_one (s,f s)
  have hv : rowVariance H v x ≤ 1/4 := by
    have a := integral_mono (table_integrable (fun s => (v s)^2) (H x))
      (table_integrable v (H x)) (by
        intro s
        change (v s)^2 ≤ v s
        nlinarith only [(bv s).1,(bv s).2])
    unfold rowVariance
    nlinarith only [a,sq_nonneg ((∫ s,v s ∂H x) - 1/2)]
  let z := Real.log (12 * Fintype.card Bool * Fintype.card Unit / (3/8)) / (↑(10000:ℕ) : ℝ)
  have hz : 0 ≤ z := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
  have hu : z ≤ (42:ℝ)/100000 := by
    unfold z
    rw [show (12 * (Fintype.card Bool:ℝ) * Fintype.card Unit / (3/8)) = 2^6 by norm_num,
      Real.log_pow]
    norm_num
    linarith only [Real.log_two_lt_d9]
  have a := (h ω hw).2 x
  simp only [sub_zero,one_pow,div_one] at a
  exact lt_of_le_of_lt (a.trans (add_le_add
    (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right hv hz))
      (by norm_num : (0:ℝ) ≤ 12)) le_rfl)) (rates hz hu).1

end Tests.EmpiricalCanary
