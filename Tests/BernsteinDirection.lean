import BanditRLProof.RL.BernsteinDirection
import Tests.WeightedDeviations

open MeasureTheory ProbabilityTheory BanditRLProof.DiscountedRL Tests.SampleCanary
noncomputable section
namespace Tests.BernsteinCanary

theorem shared_bits :
    ∃ E : Set (Fin 100 → Bool), MeasurableSet E ∧ 3/4 ≤ bitSample.real E ∧
      ∀ ω ∈ E, ∀ x,
        |rowShift model (sampledKernel shared ω) (topV model reward (1/2)) x| < 1/6 := by
  have hr (x) : reward x ∈ Set.Icc 0 1 := by unfold reward; split <;> simp
  have hi := bit_results.2.2.1
  have hl := bit_results.2.2.2.1
  have hγ : (0:ℝ) ≤ 1/2 := by norm_num
  have hlt : (1:ℝ)/2 < 1 := by norm_num
  obtain ⟨E,hm,hp,h⟩ := bernstein_results bitSample model shared reward (1/2) (1/4)
    inferInstance inferInstance (fun _ i => measurable_pi_apply i) (fun _ => hi)
    (fun x i => by rw [model,Kernel.const_apply]; exact hl i)
    hr hγ hlt (by norm_num) (by norm_num)
  norm_num at hp
  refine ⟨E,hm,by linarith,?_⟩
  intro ω hw x
  apply lt_of_le_of_lt (h ω hw x)
  obtain ⟨f,hf⟩ := optimal_rule model hr hγ hlt
  have hu : f = fun _ => () := Subsingleton.elim _ _
  rw [hu] at hf
  have hv : rowVariance model (topV model reward (1/2)) x = 1/4 := by
    rw [← hf]
    exact (Tests.SpreadCanary.exact_weight hγ hlt).1 x
  have hs : Real.sqrt (rowVariance model (topV model reward (1/2)) x) = 1/2 := by
    rw [hv,Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num : (0:ℝ) < 1/2)]
    norm_num
  have he : (2 * (Fintype.card Bool:ℝ) * Fintype.card Unit / (1/4)) = 2^4 := by norm_num
  rw [hs,he,Real.log_pow]
  have hb : Real.sqrt (2 * (↑(4:ℕ) * Real.log 2) / (↑(100:ℕ) : ℝ)) < 1/4 := by
    apply (Real.sqrt_lt' (by norm_num : (0:ℝ) < 1/4)).mpr
    norm_num
    linarith only [Real.log_two_lt_d9]
  norm_num at hb ⊢
  linarith only [hb,Real.log_two_lt_d9]

theorem zero_spread {n B L : ℝ} (hn : 0 < n) (hb : 0 < B) (hl : 0 < L) :
    ∃ t : ℝ, 3/2 ≤ t*B ∧ t*B < 2 ∧ -t * (n * (B * (2*L/(3*n)))) ≤ -L := by
  obtain ⟨t,_,hd,h⟩ := bernstein_tilt hn (le_refl (0:ℝ)) hb hl
  simp only [Real.sqrt_zero,mul_zero,zero_add,add_zero] at h
  refine ⟨t,?_,hd,h⟩
  field_simp at h
  linarith only [h]

end Tests.BernsteinCanary
