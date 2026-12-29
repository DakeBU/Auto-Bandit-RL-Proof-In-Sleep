import BanditRLProof.RL.OfflineLower
open Matrix MeasureTheory ProbabilityTheory BanditRLProof.StageControl BanditRLProof.FixedRegression
namespace Tests.ReductionCanary

/-- The midpoint works for the full logs at radius one half, even before any samples. -/
theorem midpoint_log {m H : ℕ} (hm : 0 < m) (t v : ℝ) (hv : v ∈ Set.Icc (0:ℝ) 1) :
    loggedSuccess (m := m) (H := H) (n := 0) t v (1/2)
      (fun _ => Measure.dirac (1/2)) = 1 := by
  letI : NeZero m := ⟨hm.ne'⟩
  have hp : (Fintype.card (Inputs m H 0) : ℝ) ≠ 0 := by positivity
  have hi : (1:ℝ)/2 ∈ Set.Icc (v-1/2) (v+1/2) := by
    constructor <;> linarith [hv.1,hv.2]
  simp only [loggedSuccess,Measure.real_def,Measure.dirac_apply_of_mem hi,ENNReal.toReal_one,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one,inv_mul_cancel₀ hp,tape_total]

/-- Even with the entire log, 32768 samples per date cannot cover both endpoints. -/
theorem eight_dates (π : Rule (Layer 4) Bool)
    (A : LogData 4 8 32768 → Measure ℝ) (hA : ∀ x, IsProbabilityMeasure (A x)) :
    ∃ t M, layerSpec (m := 4) 8 t M ∧
      ∀ p, loggedSuccess t (runV (reverseData M 8) π 8 p (Sum.inl ())) (1/4) A < 9/10 := by
  obtain ⟨t,M,_,hs,_,_,_,hf⟩ := fixed_lower 4 8 32768 (1/4) π A (by decide)
    (by decide) (by norm_num) (by norm_num) (by norm_num) hA
  exact ⟨t,M,hs,hf⟩

end Tests.ReductionCanary
