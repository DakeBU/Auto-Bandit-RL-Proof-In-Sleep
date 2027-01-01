import BanditRLProof.RL.DirectionalPlanning
import Tests.GenerativeSampling

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary
noncomputable section
namespace Tests.CrudeCanary

theorem hundred_draws :
    100 < 2 * (Fintype.card Bool : ℝ) *
      Real.log (2 * Fintype.card Bool * Fintype.card Unit / (1/4)) /
      ((1-1/2)^4 * (1/2)^2) ∧
    ∃ E : Set (Fin 100 → Bool), MeasurableSet E ∧ 3/4 ≤ bitSample.real E ∧
      ∀ ω ∈ E,
        ‖topQ model reward (1/2) - topQ (sampledKernel shared ω) reward (1/2)‖ < 1/2 ∧
        ‖topQ model reward (1/2) - evalQ (sampledKernel shared ω) reward (1/2) (fun _ => ())‖ < 1/2 := by
  have he : (2 * (Fintype.card Bool:ℝ) * Fintype.card Unit / (1/4)) = 2^4 := by norm_num
  constructor
  · rw [he,Real.log_pow]
    norm_num
    linarith only [Real.log_two_gt_d9]
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  have hi := bit_results.2.2.1
  have hl := bit_results.2.2.2.1
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨E,hm,hp,h⟩ := crude_results bitSample model shared reward (1/2) (1/4)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) (fun _ => hi)
    (fun x i => by rw [model,Kernel.const_apply]; exact hl i)
    hr hγ hlt (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨E,hm,by linarith,?_⟩
  intro ω hw
  obtain ⟨f,hf⟩ := optimal_rule model hr hγ hlt
  have hu : f = fun _ => () := Subsingleton.elim _ _
  rw [hu] at hf
  have hδ : (1/2:ℝ) / (1-1/2)^2 *
      Real.sqrt (2 * Real.log (2 * Fintype.card Bool * Fintype.card Unit / (1/4)) / (↑(100:ℕ) : ℝ)) <
      1/2 := by
    rw [he,Real.log_pow]
    have hb : Real.sqrt (2 * (↑(4:ℕ) * Real.log 2) / (↑(100:ℕ) : ℝ)) < 1/4 := by
      apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/4)).mpr
      norm_num
      linarith only [Real.log_two_lt_d9]
    linarith only [hb]
  exact ⟨lt_of_le_of_lt (h ω hw).1 hδ,lt_of_le_of_lt ((h ω hw).2 _ hf) hδ⟩

end Tests.CrudeCanary
end
